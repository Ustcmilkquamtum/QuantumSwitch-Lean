import Accuracy.Optimal.Precision.Support

/-!
# Size of the Wirtinger score

The Gaussian part costs 32 k. The cutoff derivative costs only 16 k
even when estimated entrywise in Hilbert–Schmidt norm. This estimate
precedes the common scalar change of variables.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory

namespace Prior.Window

variable {O : Angles k K} (W : Window O)

def wC (x : Point k) := (W.w x : ℂ)

def grad (x : Point k) : CMatrix (Pair k) := Matrix.of fun p q => wir (p,q) W.wC x

def score (x : Point k) : CMatrix (Pair k) :=
  W.wC x • Matrix.of (fun i j => conj (x (i,j))) - W.grad x

theorem score_entry (p q : Pair k) (x : Point k) :
    W.score x p q = conj (x (p,q)) * W.wC x - wir (p,q) W.wC x := by
  simp [score,grad,mul_comm]

theorem wC_regular : ContDiff ℝ 1 W.wC := Complex.ofRealCLM.contDiff.comp W.regular

theorem wC_support : tsupport W.wC ⊆ tsupport W.w := by
  apply closure_mono
  exact fun x hx h => hx (by simp [wC,show W.w x = 0 from h])

theorem wC_compact : HasCompactSupport W.wC :=
  HasCompactSupport.intro W.compact (fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (W.wC_support hh)))

theorem score_off {x : Point k} (hx : x ∉ tsupport W.w) : W.score x = 0 := by
  have he : x ∉ tsupport W.wC := fun h => hx (W.wC_support h)
  ext i p
  simp only [score_entry,wir_off _ he,image_eq_zero_of_notMem_tsupport he,
    mul_zero,sub_zero,Matrix.zero_apply]

variable [NeZero k]

theorem grad_bound (x : Point k) : Bound ((16 * (k:ℝ))^2) (W.grad x) := by
  apply (hs_bound _).mono
  refine (hs_of_entries (M := W.grad x) (fun i j => W.slope (i,j) x)).trans (le_of_eq ?_)
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

theorem score_bound {x : Point k} (hx : x ∈ tsupport W.w) :
    Bound ((64 * (k:ℝ))^2) (W.score x) := by
  have hu : Bound ((32 * (k:ℝ))^2) (Gaussian.array x) :=
    (Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) (W.support hx none) 2)
  have hv : ‖W.wC x‖^2 ≤ 1 := by
    rw [wC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.bounds _).1]
    exact pow_le_one₀ (W.bounds x).1 (W.bounds x).2
  have hb := (hu.conjugate.scalar (W.wC x)).mono
    (mul_le_of_le_one_left (by positivity) hv)
  exact (hb.sub (W.grad_bound x)).mono (by nlinarith only [sq_nonneg (k:ℝ)])

end Prior.Window

end QuantumSwitch.Accuracy.Optimal.Precision
