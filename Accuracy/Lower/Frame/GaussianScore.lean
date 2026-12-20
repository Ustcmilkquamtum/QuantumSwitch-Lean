import Accuracy.Lower.Frame.Cutoff
import Accuracy.Lower.Frame.DifferentiateProjection

/-!
# Horizontal integration by parts

Along the kernel of the sampled matrix the derivative of the Gaussian
density contributes zero. The two remaining terms come from the
projection and the smooth cutoff. All scores are unnormalized.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian MeasureTheory
open scoped ComplexConjugate

namespace Cutoff

variable {h k : ℕ} (c : Cutoff h k)

def weightC (x : Sample h k) := (c.w x : ℂ)

def multiplier (i r : Pair k) (x : Sample h k) :=
  c.weightC x * nullProjector (sampled x) i r

def gradient (x : Sample h k) : Matrix (Pair k) (Pair h) ℂ :=
  Matrix.of fun i p => (scale k : ℂ)⁻¹ * wir (p,i) c.weightC x

def score (x : Sample h k) : Matrix (Pair k) (Pair h) ℂ :=
  (c.weightC x * (nullProjector (sampled x)).trace) • rightInverse (sampled x)
    - nullProjector (sampled x) * c.gradient x

theorem weightC_regular : ContDiff ℝ 1 c.weightC :=
  Complex.ofRealCLM.contDiff.comp c.regular

theorem weightC_support : tsupport c.weightC ⊆ tsupport c.w := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [weightC,show c.w x = 0 from h])

theorem multiplier_support (i r : Pair k) :
    tsupport (c.multiplier i r) ⊆ tsupport c.w := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [multiplier,weightC,show c.w x = 0 from h])

theorem multiplier_compact (i r : Pair k) : HasCompactSupport (c.multiplier i r) :=
  HasCompactSupport.intro c.compact (fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (c.multiplier_support i r hh)))

theorem multiplier_regular (i r : Pair k) : ContDiff ℝ 1 (c.multiplier i r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport c.w
  · exact c.weightC_regular.contDiffAt.mul
      (projection_entry_regular (c.support hx).2.1.full i r)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (c.multiplier_support i r hh)))

theorem score_off {x : Sample h k} (hx : x ∉ tsupport c.w) : c.score x = 0 := by
  have he : x ∉ tsupport c.weightC := fun h => hx (c.weightC_support h)
  have hg : c.gradient x = 0 := by
    ext i p
    simp [gradient,wir_off _ he]
  simp [score,hg,image_eq_zero_of_notMem_tsupport he]

variable [NeZero k]

private theorem scale_ne : (scale k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (scale_pos k).ne'

private theorem gaussian_term {x : Sample h k} (hx : FullRows (sampled x))
    (p : Pair h) (i : Pair k) :
    (∑ r, conj (x (p,r)) * c.multiplier i r x) = 0 := by
  apply mul_left_cancel₀ (scale_ne (k := k))
  have he : (nullProjector (sampled x) * (sampled x)ᴴ) i p = 0 := by
    rw [hx.adjoint_horizontal]
    rfl
  rw [mul_zero,← mul_zero (c.weightC x)]
  conv => rhs; rhs; rw [← he]
  rw [Finset.mul_sum,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.conjTranspose_apply,sampled_entry,← starRingEnd_apply,map_mul,
    Complex.conj_ofReal,multiplier]
  ring

private theorem divergence {x : Sample h k} (hx : FullRows (sampled x))
    (p : Pair h) (i : Pair k) :
    (∑ r, wir (p,r) (c.multiplier i r) x) =
      (scale k : ℂ) * (nullProjector (sampled x) * c.gradient x) i p +
      c.weightC x * (-((scale k : ℂ) * rightInverse (sampled x) i p) *
        (nullProjector (sampled x)).trace) := by
  rw [← projection_divergence hx,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold multiplier
  rw [wir_mul _ (c.weightC_regular.differentiable (by simp) x)
    ((projection_entry_regular hx i r).differentiableAt (by simp))]
  rw [gradient,Matrix.of_apply]
  have hn := scale_ne (k := k)
  field_simp

theorem score_identity (p : Pair h) (i : Pair k) (x : Sample h k) :
    (∑ r, (conj (x (p,r)) * c.multiplier i r x - wir (p,r) (c.multiplier i r) x)) =
      (scale k : ℂ) * c.score x i p := by
  by_cases hx : x ∈ tsupport c.w
  · have hf := (c.support hx).2.1.full
    rw [Finset.sum_sub_distrib,c.gaussian_term hf,c.divergence hf,
      score,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · rw [c.score_off hx,Matrix.zero_apply,mul_zero]
    apply Finset.sum_eq_zero
    intro r _
    have h : x ∉ tsupport (c.multiplier i r) := fun h => hx (c.multiplier_support i r h)
    rw [image_eq_zero_of_notMem_tsupport h,wir_off _ h,mul_zero,sub_zero]

theorem ibp (hk : h ≤ k) (a : Word k) (p : Pair h) (i : Pair k) :
    EqualMean (standard (Active h k))
      (fun x => (c.w x : ℂ) * a.direction (pad hk (sampled x))
        (nullProjector (sampled x)) (pairs hk p) i)
      (fun x => c.score x i p * a.value (pad hk (sampled x))) := by
  let f := fun x => a.value (pad hk (sampled x))
  have ht (r : Pair k) (_ : r ∈ Finset.univ) :
      EqualMean (standard (Active h k))
        (fun x => c.multiplier i r x * wir (p,r) f x)
        (fun x => (conj (x (p,r))*c.multiplier i r x -
          wir (p,r) (c.multiplier i r) x)*f x) := by
    have he := wir_ibp (p,r) (c.multiplier_regular i r) (c.multiplier_compact i r)
      (a.regular hk)
    exact ⟨he.left,he.right,he.eq⟩
  refine ((EqualMean.sum Finset.univ ht).scale (scale k : ℂ)⁻¹).congr ?_ ?_
  · intro x
    rw [Finset.mul_sum,Word.direction,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold f
    rw [a.wirtinger,multiplier,weightC]
    have hn := scale_ne (k := k)
    field_simp
  · intro x
    rw [← Finset.sum_mul,c.score_identity]
    unfold f
    have hn := scale_ne (k := k)
    field_simp

end Cutoff
end QuantumSwitch.Accuracy.Lower.Frame
