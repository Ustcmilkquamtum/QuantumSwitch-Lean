import Accuracy.Score.Wirtinger.Differentiation

/-!
# Physical score of a private polynomial branch

The only occurrence of L in the reference marginal is through Lᴴ L.
Replacing this metric by 1-Kᴴ K gives a polynomial response on the
whole matrix space and yields the actual Haar mean of J.
-/

open Matrix QIT MeasureTheory QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {m q : ℕ} {K : CMatrix I}
  {p : ℝ} {x : Raw I}

def raw (H : Branch I m q) (K : CMatrix I) : CMatrix I :=
  reduction H (power m (1 - gram K)) (monomial q K * (monomial q K)ᴴ)ᵀ

theorem raw_marginal (H : Branch I m q) (K L : CMatrix I) (hL : Lᴴ*L = 1 - gram K) :
    raw H K = marginal H K L := by
  rw [raw, reduction, Matrix.transpose_transpose, ← hL, ← power_mul, ← power_adjoint,
    ← slide]
  simp only [marginal, recordState, recordVector, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem gram_smooth (I : Type) [Fintype I] [DecidableEq I] :
    ContDiff ℝ 1 (gram (I := I)) := (adjoint I).contDiff.mul contDiff_id

theorem raw_smooth (H : Branch I m q) : ContDiff ℝ 1 (raw H) := by
  apply smooth_entries
  intro i j
  simp only [raw, reduction_entry, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, monomial, Matrix.of_apply, power, Words.tensor_entry,
    Matrix.sub_apply]
  refine ContDiff.sum fun a _ => ContDiff.sum fun c _ => ContDiff.sum fun b _ =>
    ContDiff.sum fun d _ => ?_
  exact ((contDiff_const.mul (ContDiff.sum fun _ _ =>
    (contDiff_prod fun t _ => (entry (d.1 t) (d.2 t)).contDiff).mul
      (Complex.conjCLE.contDiff.comp (contDiff_prod fun t _ =>
        (entry (b.1 t) (b.2 t)).contDiff)))).mul contDiff_const).mul
      (contDiff_prod fun t _ => contDiff_const.sub
        ((entry (c t) (a t)).contDiff.comp (gram_smooth I)))

def metricMap (H : Branch I m q) (P : CMatrix (Words m I)) : MatrixMap (Pairs q I) I where
  toFun A := partialTraceB (H * A * Hᴴ * ((1 : CMatrix I) ⊗ₖ P))
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul, partialTraceB_add]
  map_smul' z A := by simp only [Matrix.mul_smul, Matrix.smul_mul, partialTraceB_smul,
    RingHom.id_apply]

variable [Nonempty I]

theorem raw_average (H : Branch I m q) : average (raw H) = F H ∘ gram := by
  funext K
  let P := power m (1 - gram K)
  have hh (U : Orbit I) :
      raw H (act U K) = metricMap H P (particle q K U) := by
    rw [raw, reduction, Matrix.transpose_transpose, gram_act]
    rfl
  rw [average, Function.comp_apply]
  simp_rw [hh]
  refine ((metricMap H P).toContinuousLinearMap.integral_comp_comm (particle_integrable_at K q)).trans ?_
  change partialTraceB (H * (∫ U, particle q K U ∂unitaryHaarMeasure) *
    Hᴴ * ((1 : CMatrix I) ⊗ₖ P)) = _
  rw [average_raw, Matrix.sum_mul, marginal_sum]
  simp only [P, F, reduction, density, gram, power_transpose]

theorem raw_J (H : Branch I m q) (hk : IsUnit K) :
    J (F H ∘ gram) K = ∫ U : Orbit I, J (raw H) (U.valᵀ * K) ∂unitaryHaarMeasure := by
  rw [← raw_average, orbit_J (raw_smooth H) hk]
  rfl

theorem raw_low {H : Branch I m q} {α : ℝ} {ℓ : ℕ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hℓ : q ≤ ℓ) (hx : ‖scaled x‖ ≤ 1/2) (hK : gram K = success p x) (hk : IsUnit K)
    (L : CMatrix I) (hL : Lᴴ*L = 1 - gram K) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) *
      (∫ U : Orbit I, marginal H (U.valᵀ * K) L ∂unitaryHaarMeasure).trace.re ≤
      (∫ U : Orbit I, J (raw H) (U.valᵀ * K) ∂unitaryHaarMeasure).re := by
  rw [← raw_J H hk, ← physical_F H K L hL]
  exact physical_low hH ha hp hq hℓ hx hK hk

end QuantumSwitch.Accuracy.Score.Wirtinger
