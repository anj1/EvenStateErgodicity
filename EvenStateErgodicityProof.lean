import EvenStateErgodicity
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace EvenStateCA

open Equiv Equiv.Perm

/-- Configurations of the first three cells over an arbitrary alphabet. -/
abbrev Config (A : Type*) := A × A × A

-- This coordinate change sends `(z, x, y)` to `(x, y, z)`.
private def rotate {A : Type*} : Config A ≃ Config A :=
  (Equiv.prodComm A (A × A)).trans (Equiv.prodAssoc A A A)

private def updateFirst {A : Type*} (b : Perm A) : Perm (Config A) :=
  Equiv.prodCongrLeft fun _ : A × A => b

private def updateLast {A : Type*} (π : A → Perm A) : Perm (Config A) :=
  Equiv.prodCongrRight fun _ : A => Equiv.prodCongrRight π

/-- Simultaneous three-cell update, factored from right to left so that
each update reads the old state of its left neighbour. -/
def step3 {A : Type*} (b : Perm A) (π : A → Perm A) : Perm (Config A) :=
  updateFirst b * rotate.permCongr (updateLast π) * updateLast π

@[simp] theorem step3_apply {A : Type*} (b : Perm A) (π : A → Perm A) (x y z : A) :
    step3 b π (x, y, z) = (b x, π x y, π y z) := by
  unfold step3
  rfl

private theorem units_pow_even (u : ℤˣ) {n : ℕ} (hn : Even n) : u ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul, pow_mul, Int.units_sq, one_pow]

/-- Over an even-sized alphabet, the three-cell update is an even permutation. -/
theorem step3_sign_eq_one {A : Type*} [Fintype A] [DecidableEq A]
    (hk : Even (Fintype.card A)) (b : Perm A) (π : A → Perm A) :
    sign (step3 b π) = 1 := by
  have hFirst : sign (updateFirst b) = 1 := by
    rw [updateFirst, sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, Fintype.card_prod]
    exact units_pow_even _ (hk.mul_right _)
  have hLast : sign (updateLast π) = 1 := by
    rw [updateLast, sign_prodCongrRight, Finset.prod_const, Finset.card_univ]
    exact units_pow_even _ hk
  simp [step3, hFirst, hLast]

private theorem sign_eq_neg_one_of_fullCycle {α : Type*}
    [Fintype α] [DecidableEq α] [Nontrivial α] {p : Perm α}
    (he : Even (Fintype.card α)) (h : FullCycle p) : sign p = -1 := by
  have hmoved (x : α) : p x ≠ x := by
    intro hx
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨n, hn⟩ := h x y
    exact hy (hn.symm.trans (Function.iterate_fixed hx n))
  obtain ⟨x⟩ : Nonempty α := inferInstance
  have hcycle : p.IsCycle := by
    refine ⟨x, hmoved x, fun {y} _ => ?_⟩
    obtain ⟨n, hn⟩ := h x y
    exact ⟨(n : ℤ), by simpa only [zpow_natCast, coe_pow] using hn⟩
  have hsupport : p.support = Finset.univ := by
    ext y
    simp [mem_support, hmoved]
  rw [hcycle.sign, hsupport, Finset.card_univ, units_pow_even _ he]

/-- Three sites already obstruct complete ergodicity for an even alphabet. -/
theorem no_even_state_ergodicity {A : Type*} [Fintype A] [DecidableEq A]
    (hk : Even (Fintype.card A)) (hA : 2 ≤ Fintype.card A)
    (b : Perm A) (π : A → Perm A) : ¬ FullCycle (step3 b π) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
  intro h
  have he : Even (Fintype.card (Config A)) := by
    simpa only [Fintype.card_prod] using hk.mul_right (Fintype.card A * Fintype.card A)
  have hsign := sign_eq_neg_one_of_fullCycle he h
  rw [step3_sign_eq_one hk b π] at hsign
  exact (by decide : (1 : ℤˣ) ≠ -1) hsign

/-- No choice of boundary and local transition permutations gives a full cycle
on the three-cell configurations of an even-sized alphabet. -/
theorem no_even_state_ergodic_rule {A : Type*} [Fintype A] [DecidableEq A]
    (hk : Even (Fintype.card A)) (hA : 2 ≤ Fintype.card A) :
    ¬ ∃ (b : Perm A) (π : A → Perm A), FullCycle (step3 b π) := by
  rintro ⟨b, π, h⟩
  exact no_even_state_ergodicity hk hA b π h

private def prefixThreeEquiv (k : ℕ) : Prefix k 3 ≃ Config (Fin k) :=
  (Fin.consEquiv (fun _ : Fin 3 => Fin k)).symm.trans
    ((Equiv.refl (Fin k)).prodCongr (finTwoArrowEquiv (Fin k)))

/-- The prefix of length three cannot have a full cycle. -/
theorem not_fullCycle_step_three {k : ℕ} (hk : Even k) (h : 2 ≤ k) (r : Rule k) :
    ¬ FullCycle (step (n := 2) r) := by
  intro hcycle
  apply no_even_state_ergodicity (by simpa using hk) (by simpa using h)
    r.boundary r.transition
  let e := prefixThreeEquiv k
  have hstep : Function.Semiconj e (step (n := 2) r) (step3 r.boundary r.transition) := by
    intro x
    rfl
  intro x y
  obtain ⟨n, hn⟩ := hcycle (e.symm x) (e.symm y)
  refine ⟨n, ?_⟩
  simpa only [e.apply_symm_apply, (hstep.iterate_right n).eq] using congrArg e hn

/-- An even alphabet with at least two states admits no completely ergodic rule. -/
theorem not_completelyErgodic_of_even {k : ℕ} (hk : Even k) (h : 2 ≤ k) (r : Rule k) :
    ¬ CompletelyErgodic r :=
  fun hcycle => not_fullCycle_step_three hk h r (hcycle 2)

/-- Negative answer to the even-state existence question in Section 8. -/
theorem no_even_state_ergodicity_problem : ¬ EvenStateErgodicityProblem := by
  rintro ⟨k, h, hk, r, hcycle⟩
  exact not_completelyErgodic_of_even hk (by omega) r hcycle

end EvenStateCA
