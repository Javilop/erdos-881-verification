#!/usr/bin/env python3
"""Check a pinned proof, its catalogue target, and the independent review."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time
from urllib.request import Request, urlopen

from comparison import compare

ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
N = PROJECT["number"]
REVIEW = f"Review{N}"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", *args, capture=True).strip()


def retry(action):
    for attempt in range(3):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def checkout(path, url, revision, folder=""):
    path.mkdir(parents=True, exist_ok=True)
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    if folder:
        git(path, "sparse-checkout", "init", "--cone")
        git(path, "sparse-checkout", "set", folder)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags",
                      *(["--filter=blob:none"] if folder else []), "origin", revision))
    retry(lambda: git(path, "checkout", "-q", "--detach", revision))
    require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch in {path.name}")
    require(not git(path, "status", "--porcelain"), f"Dirty checkout: {path.name}")
    print("Verified", path.name, revision)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def screen(text, name):
    # This additional check does not replace the kernel checks below.
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b"
    require(not re.search(forbidden, code), f"Unexpected token in {name}")
    require(not re.search(r"\bimport\s+Challenge\b", code), "Statement-only import")


def download(url, expected):
    def fetch():
        with urlopen(Request(url, headers={"User-Agent": "Lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == expected, f"Source mismatch at {url}")
    return data


def check_pins(repo):
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = repo / name
        require(not p.is_symlink() and p.resolve().is_relative_to(repo) and name not in files,
                "Invalid source path")
        require(digest(p.read_bytes()) == h, f"Source mismatch {name}")
        files[name] = h
    return files


def prepare(repo):
    pr = PROJECT["path"]
    source = PROJECT["repo"]
    checkout(repo, "https://github.com/" + source, PROJECT["commit"], pr)
    folder = repo / pr
    pinned = check_pins(repo)
    modules = sorted(folder.rglob("*.lean"))
    for f in modules:
        require(str(f.relative_to(repo)) in pinned, "Unlisted Lean source")
        if f.name != "Challenge.lean":
            screen(f.read_text(), str(f.relative_to(folder)))
    require(not list(folder.rglob("*.olean")), "Unexpected prebuilt module")
    print(f"Checked {len(pinned)} pinned files and {len(modules)} Lean sources including Challenge.")
    key = PROJECT["entry"]
    entry = json.loads(download(f"https://data.palomar-registry.org/entries/{key}-v1.json",
                                PROJECT["entry_digest"]))
    data, proof = entry["source"], entry["verification"]
    require(entry["id"] == key and entry["status"] == "registered" and entry["version"] == 1
            and data["repository"] == source and data["commit"] == PROJECT["commit"]
            and (data.get("project_path") or "") == pr, "Unexpected registry reference")
    require(proof["toolchain_commit"] == PROJECT["lean_commit"], "Lean pin mismatch")
    require((folder / "lean-toolchain").read_text().strip() == (ROOT / "lean-toolchain").read_text().strip()
            == entry["formalization"]["lean_toolchain"], "Toolchains differ")
    cfg = json.loads((folder / "comparator.json").read_bytes())
    for k in ["challenge", "solution"]:
        filename = cfg[k + "_module"] + ".lean"
        require(filename == k.title() + ".lean" and
                digest((folder / filename).read_bytes()) == proof[k + "_sha256"],
                f"Registry digest differs at {filename}")
    for obj in [cfg, entry["formalization"]]:
        require(obj["theorem_names"] == PROJECT["theorems"] and
                obj.get("definition_names", []) == PROJECT["definitions"] and
                set(obj["permitted_axioms"]) == STANDARD, "Registry declarations differ")
    lock = json.loads((folder / "lake-manifest.json").read_bytes())["packages"]
    pins = {d["name"]: d["revision"] for d in entry["formalization"]["project_dependencies"]}
    require(len(lock) == len(pins) and {d["name"]: d["rev"] for d in lock} == pins
            and pins["mathlib"] == PROJECT["mathlib"], "Dependency lock mismatch")
    fc = {}
    for path, h in PROJECT["catalogue"].items():
        base = "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
        fc[Path(path).name] = download(base + PROJECT["fc_commit"] + "/" + path, h).decode()
    adapter = (ROOT / (REVIEW + ".lean")).read_text()
    screen(adapter, REVIEW)
    require(adapter.count("fail_if_success") == PROJECT["controls"] >= 2, "Controls missing")
    require(re.findall(r"^#print axioms ([\w.]+)$", adapter, re.M) == PROJECT["reports"],
            "Unexpected review reports")
    require(set(PROJECT["theorems"]) <= set(PROJECT["reports"]), "Missing upstream axiom check")
    compare(folder, fc, adapter)
    print("Verified catalogue, challenge, exact solution and independent adapter.")
    return folder, lock


def build(folder, lock):
    packages = folder / ".lake/packages"
    for dep in reversed(lock):
        checkout(packages / dep["name"], dep["url"], dep["rev"])
    retry(lambda: run(folder, "lake", "exe", "cache", "get", "Mathlib"))
    run(folder, "lake", "build", "+Solution")
    own = folder / ".lake/build/lib/lean"
    require((own / "Solution.olean").is_file() and not (own / "Challenge.olean").exists(),
            "Solution required in isolation")
    for dep in lock:
        pkg = packages / dep["name"]
        require(git(pkg, "rev-parse", "HEAD") == dep["rev"] and
                not git(pkg, "status", "--porcelain", "--untracked-files=no"),
                f"Dependency changed: {dep['name']}")
    path = run(folder, "lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    return os.pathsep.join(str((folder / entry).resolve()) for entry in path.split(os.pathsep) if entry)


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected dependency for {name}: {actual}")


def check_review(out, path):
    out.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join([str(out), path])
    shutil.copyfile(ROOT / (REVIEW + ".lean"), out / (REVIEW + ".lean"))
    result = sp.run(["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                     "-DwarningAsError=true", "-o", REVIEW + ".olean", REVIEW + ".lean"],
                    cwd=out, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    print(result.stdout)
    require(result.returncode == 0, "Review failed")
    reports(result.stdout, PROJECT["reports"])
    print("Checking the rejection of a real placeholder in an isolated file.")
    (out / "Hole.lean").write_text("theorem testHole : False := by sorry\n#print axioms testHole\n")
    data = run(out, "lean", "-j1", "Hole.lean", capture=True)
    require("'testHole' depends on axioms: [sorryAx]" in data, "Missing control failure")
    try:
        reports(data, ["testHole"])
    except RuntimeError as err:
        require("Unexpected dependency" in str(err), "Wrong failure for isolated control")
    else:
        raise RuntimeError("Proof placeholder accepted")
    run(out, "leanchecker", "--fresh", "-v", REVIEW)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    os.environ.update(LEAN_NUM_THREADS="2", OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1",
                      MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.pop("LEAN_PATH", None)
    if not args.sources_only:
        version = run(ROOT, "lean", "--version", capture=True).strip()
        print(version)
        require(PROJECT["lean_commit"] in version, "Unexpected Lean version")
    storage = ROOT / ".replay"
    storage.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=storage) as temp:
        base = Path(temp)
        repo = base / "upstream"
        folder, lock = prepare(repo)
        if args.sources_only:
            print("Source checks only. Lean was not run.")
            return
        path = build(folder, lock)
        check_review(base / "review", path)
        check_pins(repo)
        require(not git(repo, "status", "--porcelain", "--untracked-files=no"),
                "A tracked file changed during compilation")
        print(f"PASS #{N}. Complete proof, {len(PROJECT['reports'])} axiom reports, "
              f"{PROJECT['controls']} changed statements, placeholder rejection and fresh replay.")


if __name__ == "__main__":
    main()
