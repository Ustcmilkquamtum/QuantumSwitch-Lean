import Accuracy.Optimal.Moments.Progress

/-! # Iteration over an adaptive physical prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k] in
theorem wave_empty (u : Axes k) (c e : Bit) (f : FrameFn k 0 X) : wave u c e f = 0 := by
  have hu (i j : Fin k) : (u.rep 0).unit (c,i) (e,j) = 0 := by
    change collectiveOp 0 (u.place (Matrix.single (c,i) (e,j) 1)) = 0
    simp [collectiveOp]
  unfold wave
  simp_rw [hu]
  funext V x
  simp [Finset.sum_apply,recordAction,perform]

theorem begin_quality (u : Axes k) (c e : Bit) (z : ℂ) (hm : 0 < m) (f : FrameFn k 0 X)
    (h : sizeField f ≤ 1) : quality u c e z m f ≤ 3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have he : waveCost u c e z (m+1) f = 0 := by
    rw [waveCost,Function.iterate_succ_apply',signal,wave_empty,wave_empty]
    simp [sizeField,weight]
  rw [quality,he,potentialValue]
  linarith

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem budget_positive : 0 < (q:ℝ) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hl := zero_lt_one.trans_le h.full
  rw [← load_id (k := k) q]
  positivity

theorem iterate (u : Axes k) (hm : 0 < m) (hm' : 64*constantRate A*m ≤ k)
    {c e : Bit} (hne : c ≠ e) {z : ℂ}
    (hz : ‖z‖ ≤ strength k (width A (load q k)) A (constantRate A)) :
    quality u c e z m (P.atCut u (-stepWidth k m (load q k)/2) (Fin.last q)) ≤
      3 * Real.exp (6*m) := by
  let s := -stepWidth k m (load q k)/2
  have hq := h.budget_positive
  have hu (t : Fin (q+1)) :
      quality u c e z m (P.atCut u s t) ≤ 3 * Real.exp ((6*((m:ℝ)/q))*t.val) := by
    induction t using Fin.induction with
    | zero =>
      have hl := zero_lt_one.trans_le h.full
      have hs : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by unfold stepWidth; positivity)) (by norm_num)
      obtain ⟨L,a,v,ht,hr⟩ := h.weighted u 0 hs
      simp only [Fin.val_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      refine begin_quality u c e z hm _ ?_
      refine ht.size.le.trans ?_
      simpa only [one_pow] using mag_square_le _ hr.norm
    | succ i ih =>
      refine (h.pay_step u i hm hm' hne hz).trans ?_
      refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
      rw [← mul_assoc 3, mul_comm _ (Real.exp (6*((m:ℝ)/q)))]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (6*((m:ℝ)/q))])
        (by positivity)
  apply (hu (Fin.last q)).trans_eq
  rw [Fin.val_last]
  congr 2
  field_simp

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
