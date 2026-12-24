"""Align the catalogue syntax and the two precise readings of order."""
import re


def declaration(text, name):
    lines = re.findall(rf"^(?:def|theorem) {name}(?=\s).*?(?=\n\n)", text + "\n\n", re.M | re.S)
    if len(lines) != 1:
        raise ValueError(f"Unexpected declaration count for {name}")
    value = " ".join(lines[0].split())
    return value.split(" :=", 1)[0] if value.startswith("theorem ") else value


def equal(left, right):
    if left != right:
        raise ValueError(f"Different source expressions: {left} / {right}")


def compare(folder, catalogue, adapter):
    fc = catalogue["881.lean"]
    basis = catalogue["Basis.lean"]
    # The additive declaration is produced by to_additive in Formal Conjectures.
    if "def IsAsymptoticMulBasisOfOrder (A : Set M) (n : ℕ) : Prop := ∀ᶠ a in cofinite, a ∈ A ^ n" not in basis:
        raise ValueError("Unexpected cofinite power definition")
    equal(declaration(adapter, "Exact"),
          "def Exact (A : Set ℕ) (k : ℕ) : Prop := ∀ᶠ n in cofinite, n ∈ k • A")
    # Expand field notation and abstract the predicate used for minimality.
    minimal = declaration(fc, "IsMinimalAsymptoticAddBasisOfOrder")
    goal = declaration(fc, "erdos_881")
    minimal = minimal.replace("def IsMinimalAsymptoticAddBasisOfOrder",
                              "def Minimal (P : Set ℕ → ℕ → Prop)")
    for term in ["A", "(A \\ B)"]:
        minimal = minimal.replace(term + ".IsAsymptoticAddBasisOfOrder", "P " + term)
        goal = goal.replace(term + ".IsAsymptoticAddBasisOfOrder", "Exact " + term)
    equal(minimal, declaration(adapter, "Minimal"))
    equal(goal.replace("IsMinimalAsymptoticAddBasisOfOrder", "Minimal Exact"),
          declaration(adapter, "erdos_881"))
    challenge = (folder / "Challenge.lean").read_text()
    defs = (folder / "Erdos881/Defs.lean").read_text()
    solution = (folder / "Solution.lean").read_text()
    for name in ["IsAsymptoticAddBasisOfOrder", "IsMinimalAsymptoticAddBasisOfOrder"]:
        equal(declaration(challenge, name), declaration(defs, name))
    for name in ["erdos_881_disproof", "erdos_881_counterexample"]:
        equal(declaration(challenge, name), declaration(solution, name))
    print("Matched the minimality predicate and the exact-order question.")
    print("The tuple and cofinite conventions are compared in Lean by Review881.exact_iff.")
