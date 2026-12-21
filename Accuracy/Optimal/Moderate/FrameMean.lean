import Accuracy.Optimal.Moderate.HalfValue

/-! # The upper bound for the closed signal after Haar averaging -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds
variable {R : Thresholds k} {b : Bit}

open MeasureTheory

theorem probability_upper {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) {a : ℝ} (ha : ∀ x, f x ≤ a) :
    (∫ x, f x ∂μ) ≤ a := by
  simpa using integral_mono hf (integrable_const a) ha

theorem joint_real {f : Basis k × Basis k → ℝ} (hf : Continuous f) :
    Integrable f (frames k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def signalMean (C : Protocol k n) (p : ℝ) (A B : Location k n) :=
  ∫ z, (closedValue C p (A.frame z.1) (B.frame z.2)).re ∂frames k

namespace Limits

variable (H : Limits R n p)

theorem half_mean (hf : A.slots ∪ B.slots = Finset.univ) {d : Bit}
    (h : ∀ W, GoodOrder C p ε A (B.frame W) b ∧ GoodOrder C p ε (B.frame W) A d)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ W, 2 * a * (halfValue C p A (B.frame W) b d).re ∂unitaryHaarMeasure) ≤
      H.halfPrice ε a := by
  let f (W : Basis k) := 2 * a * (halfValue C p A (B.frame W) b d).re
  let g (W : Basis k) := 512 * debit k * (H.work C A (B.frame W) b).re
  have hc : Continuous f := continuous_const.mul
    (Complex.continuous_re.comp (half_continuous C p A B (continuous_const (y := A.V)) continuous_id b d))
  have hi : Integrable f unitaryHaarMeasure :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g unitaryHaarMeasure :=
    (H.work_mean C A B b).1.re.const_mul _
  have he : (∫ W, g W ∂unitaryHaarMeasure) = 0 := by
    unfold g
    rw [integral_const_mul]
    have hw : (∫ W, (H.work C A (B.frame W) b).re ∂unitaryHaarMeasure) =
        (∫ W, H.work C A (B.frame W) b ∂unitaryHaarMeasure).re :=
      integral_re (H.work_mean C A B b).1
    rw [hw,(H.work_mean C A B b).2,Complex.zero_re,mul_zero]
  have hq := probability_upper (hi.add hg) (fun W =>
    H.half_order (h W).1 (h W).2 hf ha)
  change (∫ W, f W + g W ∂unitaryHaarMeasure) ≤ _ at hq
  rw [integral_add hi hg,he,add_zero] at hq
  exact hq

theorem signal_upper (hd : Disjoint A.slots B.slots) (hf : A.slots ∪ B.slots = Finset.univ)
    (hc : ∀ U V, Correct C hp hu (A.frame U) (B.frame V) ε)
    (he : ε ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * signalMean C p A B ≤ 2 * H.halfPrice ε a := by
  let f (z : Basis k × Basis k) := 2 * a * (halfValue C p (A.frame z.1) (B.frame z.2) 0 1).re
  let g (z : Basis k × Basis k) := 2 * a * (halfValue C p (B.frame z.2) (A.frame z.1) 1 0).re
  have hu : Integrable f (frames k) := joint_real (continuous_const.mul
    (Complex.continuous_re.comp (half_continuous C p A B continuous_fst continuous_snd 0 1)))
  have hv : Integrable g (frames k) := joint_real (continuous_const.mul
    (Complex.continuous_re.comp (half_continuous C p B A continuous_snd continuous_fst 1 0)))
  have hx : 2 * a * signalMean C p A B = ∫ z, f z + g z ∂frames k := by
    rw [signalMean,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f,g]
    rw [halves_eq C p (A := A.frame z.1) (B := B.frame z.2) hd hf,mul_add]
  rw [hx,integral_add hu hv,two_mul]
  unfold frames at hu hv ⊢
  rw [integral_prod f hu,integral_prod_symm g hv]
  refine add_le_add (probability_upper hu.integral_prod_left fun U => ?_)
    (probability_upper hv.integral_prod_right fun V => ?_)
  · exact H.half_mean (A := A.frame U) (B := B) hf
      (fun W => ⟨(hc U W).forward he hd,(hc U W).reverse he hd hf⟩) ha
  · exact H.half_mean (A := B.frame V) (B := A) ((Finset.union_comm _ _).trans hf)
      (fun W => ⟨(hc W V).reverse he hd hf,(hc W V).forward he hd⟩) ha

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
