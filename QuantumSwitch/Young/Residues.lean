import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial fractions for a shifted finite set of nodes

The products at the nodes are used in both the upward and downward
branching formulas. The parameter `t` allows either shift.
-/

noncomputable section
open Finset
namespace QuantumSwitch.Young

variable {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (t : ℝ) (s : Finset ι)

def residue (i : ι) : ℝ := ∏ j ∈ s.erase i, (1 + t / (x i - x j))

def ratio (z : ℝ) : ℝ := ∏ i ∈ s, (1 + t / (z - x i))

variable {s}

theorem residue_at {a : ι} (ha : a ∉ s) :
    residue x t (insert a s) a = ratio x t s (x a) := by
  rw [residue, erase_insert ha, ratio]

theorem residue_away {a i : ι} (ha : a ∉ s) (hi : i ∈ s) :
    residue x t (insert a s) i = (1 + t / (x i - x a)) * residue x t s i := by
  have hn : a ≠ i := by rintro rfl; contradiction
  rw [residue, erase_insert_of_ne hn, prod_insert (notMem_mono (erase_subset _ _) ha),
    residue]

variable {x} (hx : Function.Injective x)
include hx

theorem partial_fractions (z : ℝ) (hz : ∀ i ∈ s, z ≠ x i) :
    ratio x t s z = 1 + ∑ i ∈ s, t * residue x t s i / (z - x i) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp [ratio]
  | @insert a s ha ih =>
    have haz := hz a (mem_insert_self _ _)
    have hs (i) (hi : i ∈ s) := hz i (mem_insert_of_mem hi)
    have hne (i) (hi : i ∈ s) : x a ≠ x i :=
      hx.ne (by rintro rfl; contradiction)
    rw [show ratio x t (insert a s) z =
        (1 + t / (z - x a)) * ratio x t s z by rw [ratio, prod_insert ha, ratio],
      sum_insert ha, residue_at _ _ ha, ih _ hs, ih _ hne]
    simp only [mul_add, mul_one, add_div, mul_sum, sum_div]
    rw [add_assoc 1, add_assoc (t / _), ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [residue_away _ _ ha hi]
    have h₁ := hne i hi
    have h₂ := hs i hi
    have h₃ := h₁.symm
    field_simp [sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂, sub_ne_zero.mpr h₃, sub_ne_zero.mpr haz]
    ring

theorem moments (s : Finset ι) :
    (∑ i ∈ s, residue x t s i) = s.card ∧
    (∑ i ∈ s, residue x t s i * x i) =
      (∑ i ∈ s, x i) + (s.card : ℝ) * (s.card - 1 : ℝ) / 2 * t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne (i) (hi : i ∈ s) : x a ≠ x i :=
      hx.ne (by rintro rfl; contradiction)
    have hw (i) (hi : i ∈ s) : t * residue x t s i / (x a - x i) +
        residue x t (insert a s) i = residue x t s i := by
      rw [residue_away _ _ ha hi, ← neg_sub (x a) (x i), div_neg]
      ring
    rw [sum_insert ha, sum_insert ha, sum_insert ha, card_insert_of_notMem ha,
      residue_at _ _ ha, partial_fractions t hx _ hne]
    push_cast
    constructor
    · rw [add_assoc, ← sum_add_distrib, sum_congr rfl hw, ih.1, add_comm]
    · rw [add_mul, sum_mul, add_assoc, ← sum_add_distrib]
      have hf (i) (hi : i ∈ s) :
          t * residue x t s i / (x a - x i) * x a +
            residue x t (insert a s) i * x i =
          residue x t s i * x i + t * residue x t s i := by
        rw [eq_sub_of_add_eq' (hw i hi)]
        have he := hne i hi
        field_simp [sub_ne_zero.mpr he]
        ring
      rw [sum_congr rfl hf, sum_add_distrib, ← mul_sum, ih.1, ih.2]
      ring

end QuantumSwitch.Young
