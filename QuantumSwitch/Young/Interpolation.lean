import Mathlib.Algebra.Module.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniqueness from a finite set of resolvent evaluations

This is a vector-valued Cauchy system with one row at infinity. -/

open Finset
namespace QuantumSwitch.Young

variable {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup E] [Module ℝ E]

theorem cauchy_zero {s : Finset ι} {u : Finset κ} {x : ι → ℝ} {y : κ → ℝ}
    (hx : Function.Injective x) (hy : Set.InjOn y u)
    (hd : ∀ i ∈ s, ∀ j ∈ u, x i ≠ y j) (hc : s.card = u.card + 1)
    (A : ι → E) (hA : ∑ i ∈ s, A i = 0)
    (hB : ∀ j ∈ u, ∑ i ∈ s, (x i - y j)⁻¹ • A i = 0) :
    ∀ i ∈ s, A i = 0 := by
  induction u using Finset.induction_on generalizing s A with
  | empty =>
    rw [card_empty, zero_add, card_eq_one] at hc
    obtain ⟨a,rfl⟩ := hc
    simpa using hA
  | @insert b u hb ih =>
    rw [card_insert_of_notMem hb] at hc
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have hb' := mem_insert_self b u
    have hne (i) (hi : i ∈ s) := hd i hi b hb'
    let B (i : ι) := ((x i - x a) / (x i - y b)) • A i
    have B0 : B a = 0 := by simp [B]
    have h₀ : ∑ i ∈ s.erase a, B i = 0 := by
      have he := add_sum_erase _ B ha
      rw [B0,zero_add] at he
      rw [he]
      have h (i) (hi : i ∈ s) :
          B i = A i + (y b - x a) • ((x i - y b)⁻¹ • A i) := by
        rw [smul_smul]
        rw [show B i = (1 + (y b - x a) * (x i - y b)⁻¹) • A i by
            have he := hne i hi
            unfold B
            congr 1
            field_simp [sub_ne_zero.mpr he]
            ring, add_smul, one_smul]
      rw [sum_congr rfl h, sum_add_distrib, hA, ← smul_sum, hB b hb', smul_zero, add_zero]
    have h₁ (j) (hj : j ∈ u) : ∑ i ∈ s.erase a, (x i - y j)⁻¹ • B i = 0 := by
      have he := add_sum_erase _ (fun i => (x i - y j)⁻¹ • B i) ha
      rw [B0,smul_zero,zero_add] at he
      rw [he]
      have hj' : j ∈ insert b u := mem_insert_of_mem hj
      have hbne : y b ≠ y j := fun e => hb ((hy hb' hj' e).symm ▸ hj)
      have h (i) (hi : i ∈ s) : (x i - y j)⁻¹ • B i =
          ((y b - x a) / (y b - y j)) • ((x i - y b)⁻¹ • A i) +
          ((x a - y j) / (y b - y j)) • ((x i - y j)⁻¹ • A i) := by
        have he := hne i hi
        have he' := hd i hi j hj'
        unfold B
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr he',sub_ne_zero.mpr hbne]
        ring
      rw [sum_congr rfl h, sum_add_distrib, ← smul_sum, ← smul_sum, hB b hb',
        hB j hj', smul_zero, smul_zero, add_zero]
    have ih' := ih (hy.mono (coe_subset.mpr (subset_insert _ _)))
      (s := s.erase a) (fun i hi j hj => hd i (mem_of_mem_erase hi) j (mem_insert_of_mem hj))
      (by rw [card_erase_of_mem ha]; omega) B h₀ h₁
    have hrest (i) (hi : i ∈ s.erase a) : A i = 0 := by
      have he := div_ne_zero (sub_ne_zero.mpr (hx.ne (mem_erase.mp hi).1))
          (sub_ne_zero.mpr (hne i (mem_of_mem_erase hi)))
      have he' := congrArg (fun z => ((x i - x a) / (x i - y b))⁻¹ • z) (ih' i hi)
      simpa only [B,smul_smul,inv_mul_cancel₀ he,one_smul,smul_zero] using he'
    intro i hi
    by_cases e : i = a
    · subst i
      rw [← add_sum_erase _ A ha, sum_eq_zero hrest, add_zero] at hA
      exact hA
    exact hrest i (mem_erase.mpr ⟨e,hi⟩)

end QuantumSwitch.Young
