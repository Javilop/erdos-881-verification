/-
The exact-order target is adapted from the Formal Conjectures Authors,
under the Apache License, Version 2.0. See LICENSE-Apache-2.0.
The counterexample belongs to CRX and the Claude models credited in the
upstream README. This file checks both conventions on the same witness.
-/
module

public import Solution

@[expose] public section

open Filter
open scoped Pointwise

namespace Review881

/-- Additive specialization of the cofinite pointwise-power definition. -/
def Exact (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in cofinite, n ∈ k • A

/-- In the alternative convention the length may depend on the target. -/
def AtMost (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in cofinite, ∃ l ≤ k, n ∈ l • A

def Minimal (P : Set ℕ → ℕ → Prop) (k : ℕ) (A : Set ℕ) : Prop :=
  P A k ∧ ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ P (A \ B) k

/-- The project uses Fin-indexed tuples and the atTop filter on naturals. -/
theorem exact_iff (A : Set ℕ) (k : ℕ) :
    Exact A k ↔ Erdos881.IsAsymptoticAddBasisOfOrder A k := by
  simp only [Exact, Erdos881.IsAsymptoticAddBasisOfOrder,
    Nat.cofinite_eq_atTop, Set.mem_nsmul_iff_sum]

theorem minimal_iff (A : Set ℕ) (k : ℕ) :
    Minimal Exact k A ↔ Erdos881.IsMinimalAsymptoticAddBasisOfOrder k A := by
  simp only [Minimal, Erdos881.IsMinimalAsymptoticAddBasisOfOrder, exact_iff]

/-- The Formal Conjectures question, using the pointwise-sum convention. -/
theorem erdos_881 :
    ¬ ∀ (k : ℕ) (A : Set ℕ),
      Minimal Exact k A →
        ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ Exact (A \ B) (k + 1) := by
  simp only [minimal_iff, exact_iff]
  exact Erdos881.erdos_881_disproof

/-- A deletion can remove zero. Recover zero by deleting one fewer
element. This leaves an infinite deletion and allows padding each sum. -/
theorem restore_zero {A B : Set ℕ} {k d : ℕ} (h0 : 0 ∈ A)
    (hB : B.Infinite) (hkd : k ≤ d) (h : AtMost (A \ B) k) :
    (B \ {0}).Infinite ∧ Exact (A \ (B \ {0})) d := by
  have incl : A \ B ⊆ A \ (B \ {0}) :=
    fun _ hx => ⟨hx.1, fun hb => hx.2 hb.1⟩
  have hz : 0 ∈ A \ (B \ {0}) :=
    ⟨h0, fun hb => hb.2 (Set.mem_singleton 0)⟩
  refine ⟨hB.sdiff (Set.finite_singleton 0), ?_⟩
  apply Filter.Eventually.mono h
  rintro n ⟨l, hl, hn⟩
  exact Set.nsmul_subset_nsmul incl hz (hl.trans hkd) hn

/-- The same set witnesses failure for all shorter lengths simultaneously.
No infinite subset is removable even with variable-length representations. -/
theorem simultaneous :
    ∃ A : Set ℕ, 0 ∈ A ∧ Minimal Exact 17 A ∧ Minimal AtMost 17 A ∧
      ∀ B ⊆ A, B.Infinite → ∀ k ≤ 18, ¬ AtMost (A \ B) k := by
  obtain ⟨A, h0, hm, hbad⟩ := Erdos881.erdos_881_counterexample
  have all : ∀ B ⊆ A, B.Infinite → ∀ k ≤ 18, ¬ AtMost (A \ B) k := by
    intro B hBA hB k hk h
    obtain ⟨hinf, hex⟩ := restore_zero h0 hB hk h
    exact hbad (B \ {0}) (fun _ hx => hBA hx.1) hinf ((exact_iff _ _).mp hex)
  have he := (minimal_iff A 17).mpr hm
  refine ⟨A, h0, he, ⟨?_, fun {B} hsub hinf => all B hsub hinf 17 (by decide)⟩, all⟩
  exact Filter.Eventually.mono he.1 fun _ hn => ⟨17, le_rfl, hn⟩

theorem at_most_answer :
    ¬ ∀ (k : ℕ) (A : Set ℕ),
      Minimal AtMost k A →
        ∃ B ⊆ A, B.Infinite ∧ AtMost (A \ B) (k + 1) := by
  intro h
  obtain ⟨A, _, _, hm, hno⟩ := simultaneous
  obtain ⟨B, hBA, hinf, hsum⟩ := h 17 A hm
  exact hno B hBA hinf 18 le_rfl hsum

example : True := by
  have _original := simultaneous
  fail_if_success
    have _changed : ∃ A : Set ℕ, 0 ∈ A ∧ Minimal Exact 17 A ∧ Minimal AtMost 17 A ∧
        ∀ B ⊆ A, B.Infinite → ∀ k ≤ 19, ¬ AtMost (A \ B) k := simultaneous
  exact True.intro

example : True := by
  have _original := at_most_answer
  fail_if_success
    have _changed : ¬ ∀ (A : Set ℕ), Minimal AtMost 2 A →
        ∃ B ⊆ A, B.Infinite ∧ AtMost (A \ B) 3 := at_most_answer
  exact True.intro

end Review881

#print axioms Erdos881.erdos_881_disproof
#print axioms Erdos881.erdos_881_counterexample
#print axioms Review881.exact_iff
#print axioms Review881.minimal_iff
#print axioms Review881.erdos_881
#print axioms Review881.restore_zero
#print axioms Review881.simultaneous
#print axioms Review881.at_most_answer
