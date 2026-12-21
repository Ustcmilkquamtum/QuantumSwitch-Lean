import Accuracy.Optimal.Moments.Initialize

/-! # Cost of the inverse weight at half order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k] in
theorem Axes.shade_weight (u : Axes k) (v : Tape k n × X → ℂ) {s : ℝ}
    (hs : 0 ≤ s) (ht : 4*s ≤ 1) :
    weight ((u.shade n s ⊗ₖ (1 : CMatrix X)) *ᵥ v) ≤
      energy (power n (1 + (4*s) • u.select) ⊗ₖ (1 : CMatrix X)) v := by
  have he (t : ℝ) : power n (((Real.exp t:ℂ) • u.select) + (1-u.select)) = u.shade n t := by
    unfold shade strengthChange
    rw [sub_smul,one_smul,Complex.coe_smul]
    congr 1
    abel
  have hi : ((↑(1 + 4*s : ℝ):ℂ) • u.select + (1-u.select)) = 1 + (4*s) • u.select := by
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,Complex.coe_smul]
    abel
  rw [← energy_gram,Matrix.conjTranspose_kronecker,u.shade_adj,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,u.shade_add,Matrix.one_mul,← he,← u.readCut_tilt,← hi,
    ← u.readCut_tilt]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) (weight_nonneg _)
  rw [show s+s = 4*s/2 by ring]
  exact small_exp (by positivity) ht

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem reverse_weight (u : Axes k) (hm : 0 < m) (hm' : 4*A*m ≤ k) :
    sizeField (P.atCut u (stepWidth k m (load q k)) (Fin.last q)) ≤ Real.exp (4*A*m) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hs : 0 < stepWidth k m (load q k) := by unfold stepWidth; positivity
  have hx : 4*stepWidth k m (load q k) ≤ 1/A := by
    rw [stepWidth,← mul_div_assoc,div_le_div_iff₀ (by positivity) ha,one_mul]
    exact (show 4*m*A ≤ (k:ℝ) by linarith).trans (le_mul_of_one_le_right hk.le h.full)
  apply mean_weight_le
  intro V
  refine (u.shade_weight (X := P.X (Fin.last q)) (P.run V) hs.le
    (hx.trans ((div_le_one ha).mpr h.large))).trans ?_
  refine (h.controlled.count u V (by positivity) hx (Fin.last q)).trans_eq ?_
  congr 1
  unfold stepWidth
  field_simp

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
