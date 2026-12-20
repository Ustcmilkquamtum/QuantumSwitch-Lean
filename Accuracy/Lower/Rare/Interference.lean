import Accuracy.Lower.Rare.IdealSignal

/-!
# Pointwise interference inequality

The selected actual vectors are truncated only in the spectator label.
The public observable therefore incurs one tail term and one complete
channel error. The ideal replacement cost comes from its exact mass.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Experiment

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_scale)
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {k n r m : ℕ} [NeZero k] (G : Experiment k r n)

abbrev Logical (C : Protocol k n) (r : ℕ) := Log C × Pair r → ℂ

def projected (C : Protocol k n) (m : ℕ) (b : Bit) : Logical C r :=
  signal (G.order b) (G.kept C m b)

theorem projected_le {ε : ℝ} {C : Protocol k n} (h : Simulates C G.D ε)
    (he : ε ≤ G.P.p^4) (m : ℕ) (b : Bit) :
    weight (G.projected C m b) ≤ G.expense * (2 * G.P.p^2) := by
  have hn : ‖G.order b‖^2 ≤ G.expense := by
    fin_cases b
    · exact cost_right _ _
    · exact cost_left _ _
  exact (signal_weight _ _).trans
    (mul_le_mul hn (G.kept_le h he m b) (weight_nonneg _) G.expense_pos.le)

variable [NeZero r]

theorem clean_mass (b : Bit) :
    weight (filterVec (univ.map G.pairIndex) (selected G.target b)) =
      G.P.p^2 * (1-G.N.η.p)^2 := by
  have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [restricted_mass,G.clean_sector,weight_scale,G.norm_order,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,magnitude,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hr),mul_pow]

theorem rest_mass (b : Bit) :
    weight (selected G.target b -
      filterVec (univ.map G.pairIndex) (selected G.target b)) ≤ 2 * G.N.η.p * G.P.p^2 := by
  have h := split_mass (univ.map G.pairIndex) (selected G.target b)
  rw [G.clean_mass] at h
  have ht : weight (selected G.target b) = G.P.p^2 := selected_weight _ _ _ _
  linarith only [h,ht,sq_nonneg (G.P.p * G.N.η.p)]

def cross : ℂ := (Haar.gram0 G.W G.V * Haar.gram1 G.W G.V).trace

theorem clean_cross :
    correlation (G.order 1) (G.order 0)
      (filterVec (univ.map G.pairIndex) (selected G.target 1))
      (filterVec (univ.map G.pairIndex) (selected G.target 0)) =
      ((G.magnitude^2 : ℝ) : ℂ) * G.cross := by
  rw [restricted_correlation,G.clean_sector,G.clean_sector,columns_correlation]
  rfl

theorem ideal_cross :
    ‖correlation (G.order 1) (G.order 0) (selected G.target 1) (selected G.target 0) -
      ((G.magnitude^2 : ℝ) : ℂ) * G.cross‖ ≤ G.expense * (2 * G.N.η.p * G.P.p^2) := by
  rw [split_correlation (univ.map G.pairIndex),G.clean_cross,add_sub_cancel_left]
  refine (correlation_le _ _ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add (G.rest_mass 1) (G.rest_mass 0))
    G.expense_pos.le
  unfold expense at *
  linarith only [h]

theorem interference {ε : ℝ} {C : Protocol k n} (h : Simulates C G.D ε)
    (hm : 0 < m) (hn : 16*n*G.P.p ≤ m) :
    G.magnitude^2 * G.cross.re - G.expense *
      (((4:ℝ)⁻¹)^m + 4*ε + 2*G.N.η.p*G.P.p^2) ≤
      (overlap (G.projected C m 1) (G.projected C m 0)).re := by
  have h1 := (Complex.re_le_norm _).trans
    (trim_correlation G C hm hn (G.order 1) (G.order 0))
  have h2 := (Complex.re_le_norm _).trans ((G.close h).symm.interference (G.order 1) (G.order 0))
  have h3 := (Complex.re_le_norm _).trans (le_trans (le_of_eq
    (norm_sub_rev _ _)) G.ideal_cross)
  rw [Complex.sub_re] at h1 h2
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h3
  unfold expense projected
  unfold output at h1
  unfold expense at h3
  unfold correlation at *
  linarith only [h1,h2,h3]

end QuantumSwitch.Accuracy.Lower.Rare.Experiment
