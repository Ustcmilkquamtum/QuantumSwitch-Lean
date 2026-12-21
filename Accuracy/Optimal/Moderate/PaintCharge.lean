import Accuracy.Optimal.Moderate.EnergyStep

/-! # Squared directional filters and the restricted release lists -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


open scoped MatrixOrder ComplexOrder
variable [Fintype A] [Fintype B]

open Gaussian
variable [DecidableEq A] [DecidableEq B] {w : Fin k → ℂ}

theorem tint_expands (i : Fin n) (w : Fin k → ℂ) (u : Batch C A) :
    weight u ≤ weight (insideX i (tint w) u) := by
  have h : (1 : CMatrix (Fin k)) ≤ boost w (1/8) :=
    le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num)))
      (ray_nonneg w))
  have he := stageX_mono i (kron_left_mono h (zero_le_one : 0 ≤ (1 : CMatrix A))) u
  have hh := tint_energy true i i (1 : CMatrix A) w u
  simp only [ite_true,energy,one_kronecker_one,stageX_one,overlap_self,Complex.ofReal_re]
    at he hh
  exact he.trans_eq hh.symm

theorem paint_mono {I J : Finset (Fin n)} (h : I ⊆ J) (w : Fin k → ℂ) (u : Batch C A) :
    weight (paint I (tint w) u) ≤ weight (paint J (tint w) u) := by
  have hx (L : Finset (Fin n)) :
      weight (paint I (tint w) u) ≤ weight (paint (I ∪ L) (tint w) u) := by
    induction L using Finset.induction_on with
    | empty => simp
    | @insert i L hi ih =>
      rw [Finset.union_insert]
      by_cases ht : i ∈ I ∪ L
      · rwa [Finset.insert_eq_of_mem ht]
      · rw [paint_insert ht]
        exact ih.trans (tint_expands i w _)
  simpa only [Finset.union_eq_right.mpr h] using hx J

variable [NeZero k]

omit [DecidableEq A] in
theorem paint_charge (I : Finset (Fin n)) (w : Fin k → ℂ) (u : Batch C A) :
    (overlap (wire C A u)
      ((ports (xs I)).act (wordPower I.card (boost w (1/8))) (wire C A u))).re =
      weight (paint I (tint w) u) := by
  have he : weight (wire C A (paint I (tint w) u)) = weight (paint I (tint w) u) :=
    wave_weight _ _
  have h : wordPower I.card (boost w (1/8)) =
      (wordPower I.card (tint w))ᴴ * wordPower I.card (tint w) := by
    rw [wordPower_adjoint,← wordPower_mul,tint_sq]
  rw [← he,paint_wire,h,Block.act_mul,Block.act_adjoint,conjTranspose_conjTranspose,
    overlap_self,Complex.ofReal_re]

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem block_scale (E : Paper.Lower.Reverse.Block A B) (a : ℝ) (M : CMatrix B) (u : A → ℂ) :
    E.act (a • M) u = (a : ℂ) • E.act M u := by
  funext x
  simp only [Block.act_apply,Matrix.smul_apply,Complex.real_smul,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

end QuantumSwitch.Accuracy.Optimal.Moderate
