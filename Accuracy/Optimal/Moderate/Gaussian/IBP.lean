import Accuracy.Optimal.Moderate.Gaussian.Boundary
import Accuracy.Optimal.Moderate.Gaussian.Conjugate

/-!
# Gaussian integration by parts for the normalized physical coordinates

The remainder uses only the size of the undifferentiated integrand on
the physical support. The computation stops at the first derivative
of a cutoff.
-/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
open Lower Lower.Frame Gaussian

variable {k : ℕ} (p : Law k) {F : Draw k → ℂ} {M : ℝ}

theorem ibp_raw (i : Axis k) (hf : ContDiff ℝ 1 F) :
    (∫ x, (p.w x:ℂ) * wir i F x ∂standard (Axis k)) =
      (∫ x, (p.w x:ℂ) * (conj (x i) * F x) ∂standard (Axis k)) -
      ∫ x, p.boundary i F x ∂standard (Axis k) := by
  have hc : Continuous (fun x : Draw k => conj (x i) * F x) := (continuous_apply i).star.mul hf.continuous
  rw [(wir_ibp i p.weight_regular p.w_compact hf).eq,
    ← integral_sub (p.weighted hc) (p.boundary_int i hf.continuous)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [boundary]
  ring

variable [NeZero k]

theorem inv_sqrt : (k:ℂ)⁻¹ * (Real.sqrt k : ℂ) = (scale k:ℂ) := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hs : (k:ℝ)⁻¹ * Real.sqrt k = scale k := by
    rw [scale,inv_mul_eq_div,div_eq_iff hp.ne',inv_mul_eq_div,eq_div_iff (by positivity),
      ← sq,Real.sq_sqrt hp.le]
  simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast] using
    congrArg Complex.ofReal hs

theorem ibp_exact (j : Fin 3) (m : Pair k) (hf : ContDiff ℝ 1 F) :
    p.mean (fun x => conj (coord x j m) * F x) -
      (k:ℂ)⁻¹ * p.mean (fun x => δ F x (j,m)) =
      (p.normal:ℂ)⁻¹ * (scale k:ℂ) * ∫ x, p.boundary (j,m) F x ∂standard (Axis k) := by
  have he (x : Draw k) : conj (coord x j m) * F x =
      (scale k:ℂ) * (conj (x (j,m)) * F x) := by
    rw [coord,map_mul,Complex.conj_ofReal,mul_assoc]
  simp only [he,δ]
  rw [p.mean_const_mul,p.mean_const_mul,← mul_assoc (k:ℂ)⁻¹,inv_sqrt]
  unfold mean
  rw [p.ibp_raw (j,m) hf]
  ring

theorem ibp (j : Fin 3) (m : Pair k) (hf : ContDiff ℝ 1 F)
    (h : ∀ x, Good x → ‖F x‖ ≤ M) :
    ‖p.mean (fun x => conj (coord x j m) * F x) -
      (k:ℂ)⁻¹ * p.mean (fun x => δ F x (j,m))‖ ≤ M * Real.exp (-(k:ℝ)) := by
  rw [p.ibp_exact j m hf]
  exact p.normalized_boundary _ hf.continuous h

theorem ibp_bar (j : Fin 3) (m : Pair k) (hf : ContDiff ℝ 1 F)
    (h : ∀ x, Good x → ‖F x‖ ≤ M) :
    ‖p.mean (fun x => coord x j m * F x) -
      (k:ℂ)⁻¹ * p.mean (fun x => δbar F x (j,m))‖ ≤ M * Real.exp (-(k:ℝ)) := by
  have hb := p.ibp j m (conj_smooth hf) (fun x hx => by
    rw [RCLike.norm_conj]; exact h x hx)
  rw [← RCLike.norm_conj]
  simp only [map_sub,map_mul,map_inv₀,map_natCast,← p.mean_conj,δbar,starRingEnd_self_apply]
  exact hb

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
