import QuantumSwitch.Haar.SwapIntegral
import QuantumSwitch.Haar.SwapComposition

/-!
# Purity of the composition of two independent Haar channels
-/

open QIT Matrix MeasureTheory Finset
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Swap

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

def forward (X : Pairs (K × R)) := gram0 (cols ι X.1) (cols ι X.2)
def backward (X : Pairs (K × R)) := gram1 (cols ι X.1) (cols ι X.2)

omit [Nonempty K] [Nonempty R] in
theorem with_columns {Y : Type} [TopologicalSpace Y]
    (f : StiefelArray K R → StiefelArray K R → Y) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun X : Pairs (K × R) => f (cols ι X.1) (cols ι X.2)) :=
  hf.comp (((continuous_cols ι).comp continuous_fst).prodMk
    ((continuous_cols ι).comp continuous_snd))

omit [Nonempty K] [Nonempty R] in
theorem forward_continuous : Continuous (forward ι) :=
  with_columns ι gram0 gram0_continuous

omit [Nonempty K] [Nonempty R] in
theorem backward_continuous : Continuous (backward ι) :=
  with_columns ι gram1 gram1_continuous

variable {a b : ℂ}

theorem average_against (L : CMatrix (K × K) →ₗ[ℂ] ℂ)
    (h : (∫ U, action ι U (flip K) ∂unitaryHaarMeasure) =
      a • (1 : CMatrix (K × K)) + b • flip K) :
    (∫ U, L (action ι U (flip K)) ∂unitaryHaarMeasure) =
      a * L 1 + b * L (flip K) := by
  have eq : (∫ U, L (action ι U (flip K)) ∂unitaryHaarMeasure) =
      L (∫ U, action ι U (flip K) ∂unitaryHaarMeasure) :=
    L.toContinuousLinearMap.integral_comp_comm (action_integrable ι)
  rw [eq,h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem second_integral (U : Frame (K × R))
    (h : (∫ V, action ι V (flip K) ∂unitaryHaarMeasure) =
      a • (1 : CMatrix (K × K)) + b • flip K) :
    (∫ V, (forward ι (U,V) * forward ι (U,V)).trace ∂unitaryHaarMeasure) =
      scale K R ^ 2 * (a * Fintype.card K + b * against K (action ι U (flip K))) := by
  simp only [forward,gram_square]
  rw [integral_const_mul]
  congr 1
  have eq := average_against ι ((against K).comp (action ι U)) h
  simp only [LinearMap.comp_apply,action_one,against_one] at eq
  exact eq

theorem forward_integrable :
    Integrable (fun X => (forward ι X * forward ι X).trace) (law (K × R)) :=
  ((forward_continuous ι).matrix_mul (forward_continuous ι)).matrix_trace
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem double_integral
    (h : (∫ V, action ι V (flip K) ∂unitaryHaarMeasure) =
      a • (1 : CMatrix (K × K)) + b • flip K) :
    (∫ X, (forward ι X * forward ι X).trace ∂law (K × R)) =
      scale K R ^ 2 * (a * Fintype.card K +
        b * (a * Fintype.card K + b * (Fintype.card K : ℂ)^2)) := by
  have hi : Integrable (fun U => against K (action ι U (flip K))) unitaryHaarMeasure :=
    (against K).toContinuousLinearMap.integrable_comp (action_integrable ι)
  rw [integral_prod _ (forward_integrable ι)]
  simp_rw [second_integral ι _ h]
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul b,average_against ι (against K) h,against_one,against_flip]
  simp

def moment (k r : ℝ) : ℝ := r^4 * (alpha k r * (1+beta k r)/k + beta k r ^ 2)

theorem exact_moment (hr : 2 ≤ Fintype.card R) :
    (∫ X, (forward ι X * forward ι X).trace.re ∂law (K × R)) =
      moment (Fintype.card K) (Fintype.card R) := by
  have hp : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : (∫ X, (forward ι X * forward ι X).trace ∂law (K × R)) =
      (moment (Fintype.card K) (Fintype.card R) : ℂ) := by
    rw [double_integral ι (integral_swap ι hr),scale,moment]
    push_cast
    field_simp
    ring
  exact (integral_re (forward_integrable ι)).trans (congrArg Complex.re h)

theorem moment_bound {k r : ℝ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    moment k r ≤ r^2 * (1 + 2*(r/k)^2) := by
  obtain ⟨_,ha,hb,hb'⟩ := bounds hk hr
  have hk' : 0 < k := by linarith
  have hr' : 0 < r := by linarith
  have ht : 1 + beta k r ≤ 2 := by
    have h1 : 1/r ≤ 1 := (div_le_one hr').mpr (by linarith)
    linarith
  calc
    moment k r ≤ r^4 * ((1/k) * 2/k + (1/r)^2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul ha ht (by positivity) (by positivity)) hk'.le)
          (pow_le_pow_left₀ hb hb' 2)) (by positivity)
    _ = _ := by field_simp; ring

end QuantumSwitch.Haar.Swap
