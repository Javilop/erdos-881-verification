# Erdős 881 — a counterexample under either length convention

**Answer.** No. An order-17 basis exists for which deleting any infinite subset destroys the order-18 property. The same set works with variable lengths up to 18, even if the deleted subset contains zero.

## Credit and scope

The counterexample, construction and original Lean proofs are the work of [CRX using Claude models](https://github.com/max-otc/crx-erdos-881/tree/41353a7b3b1e9faf39b1360da42099d8e0fd251d), registered by Max Guillabert in [Palomar 2026-12-03-000121](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000121&version=1). Their [Challenge](https://github.com/max-otc/crx-erdos-881/blob/41353a7b3b1e9faf39b1360da42099d8e0fd251d/Challenge.lean#L38-L44) already indicates the implication for the other convention. This review supplies an explicit proof of that implication in Lean.

The [catalogue](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/881.lean) credits the statement to the Formal Conjectures project. The upstream team credits Srijan Roy for its formalization. The separate positive result at order two is due to [Bruce Lee](https://github.com/google-deepmind/formal-conjectures/pull/7858). Here minimality has the meaning used in [the general question](https://erdosproblemaday.com/problem/881), namely failure at the same order after *every infinite deletion*. There is no assertion of failure after deletion of just one element.

## What changes when zero is deleted

For natural numbers the cofinite filter equals the filter of sufficiently large integers. The [additive version of the catalogue definition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean#L74-L107) uses a pointwise sumset. The project uses a tuple indexed by a finite type. The proof of `exact_iff` equates these two descriptions for every set and every order. The formalized question follows via `minimal_iff`.

Padding a sum by zeros requires zero in the remaining set. Given an infinite deletion $B$ from the upstream witness $A$, remove only $B'=B\setminus\{0\}$ instead. This is still infinite. Every sum of at most $k\le18$ terms from $A\setminus B$ is a sum of exactly 18 terms from $A\setminus B'$, since the latter set contains zero. If the shorter, variable-length representations covered every sufficiently large integer, the latter set would be a basis of exact order 18. The upstream theorem rules this out. Taking $k=17$ proves the corresponding minimality. Taking $k=18$ disproves the assertion for the alternative convention.

The review checks this argument as `restore_zero`, `simultaneous` and `at_most_answer`. It uses the two public proof terms directly. The negative controls change the cutoff to 19 and restrict the disproof to order two. A control tests whether the supplied proof term has the altered type. It makes no claim that every altered statement is false.

## Reproduce the verification

1. Install Lean 4.35.0-rc2 and Git. The [workflow](.github/workflows/check.yml) includes the Linux release digest. Run from a clean checkout with Python 3.11 or later.
2. Run `python3 -B -u verify.py --sources-only` for the registry, source and catalogue comparisons. See [the pins](project.json) and [file digests](sources.sha256). This mode stops before compiling.
3. Run `python3 -B -u verify.py` for the complete check. It fetches the pinned proof into a fresh directory, checks the package revisions, obtains the standard mathlib cache and builds the solution from source. It leaves the statement-only Challenge out of the import graph.
4. The verifier compiles [Review881.lean](Review881.lean) with warnings as errors, checks 8 named axiom reports, requires rejection of 2 changed statements and tests the axiom filter on a real placeholder in a separate file. It runs `leanchecker --fresh -v Review881` on the checked module and its imports. The accepted axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`.

The [comparison code](comparison.py) records the exact scope of the source checks. The Lean review adapts the Formal Conjectures statement under [Apache 2.0](LICENSE-Apache-2.0). Linked upstream proof files are fetched at verification time under their original terms.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
