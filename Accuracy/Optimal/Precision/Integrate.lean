import Accuracy.Optimal.Precision.Price
import Accuracy.Optimal.Precision.Response
import Accuracy.Lower.Frame.Law

/-!
# Integration by parts on a single private Gram matrix

The response must be written in raw coordinates before applying this
identity. There is no differentiation of the adaptive private history.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory

namespace Prior

abbrev Form (k : ℕ) := Point k → CMatrix (Pair k)

def Smooth (f : Form k) : Prop := ∀ p q, ContDiff ℝ 1 (fun x => f x p q)

def factor (k : ℕ) (z : ℝ) := ((k : ℂ)⁻¹)^2 * (size k z : ℂ)⁻¹

def signal (z : ℝ) (f : Form k) (x : Point k) :=
  factor k z * ∑ p, ∑ q, wir (p,q) (fun y => f y p q) x

def ideal (k : ℕ) (z : ℝ) : Form k := fun x =>
  ((2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2) • matrix z x

theorem ideal_smooth (k : ℕ) (z : ℝ) : Smooth (ideal k z) := by
  intro p q
  exact contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℂ (p,q)))

variable {O : Angles k K} {z : ℝ}

theorem Window.transfer (W : Window O) (z : ℝ) {f : Form k} (hf : Smooth f) :
    EqualMean (standard (Ix k))
      (fun x => W.wC x * signal z f x)
      (fun x => factor k z * contract (W.score x) (f x)) := by
  have ht (p q : Pair k) :
      EqualMean (standard (Ix k))
        (fun x => W.wC x * wir (p,q) (fun y => f y p q) x)
        (fun x => W.score x p q * f x p q) := by
    simp only [Window.score_entry]
    have he := wir_ibp (p,q) W.wC_regular W.wC_compact (hf p q)
    exact ⟨he.left,he.right,he.eq⟩
  refine ((EqualMean.sum Finset.univ (fun p _ =>
    EqualMean.sum Finset.univ (fun q _ => ht p q))).scale (factor k z)).congr ?_ (fun _ => rfl)
  intro x
  rw [signal,mul_left_comm (W.wC x)]
  simp only [Finset.mul_sum]

variable [NeZero k]

theorem ideal_signal (k : ℕ) [NeZero k] (hz : 0 < z) (x : Point k) :
    signal z (ideal k z) x = (2:ℂ)⁻¹ := by
  have he (p q : Pair k) : wir (p,q) (fun y => ideal k z y p q) x =
      (2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2 * (size k z : ℂ) := by
    let g : Point k → ℂ := fun y => y (p,q)
    have hg : DifferentiableAt ℝ g x := (hasFDerivAt_apply (p,q) x).differentiableAt
    change wir (p,q) (fun y => _ * ((size k z : ℂ) * g y)) x = _
    rw [wir_const_mul _ _ (f := fun y => (size k z : ℂ) * g y) ((differentiableAt_const _).mul hg),wir_const_mul _ _ hg]
    unfold g
    rw [wir_apply,ite_eq_left rfl,mul_one]
  simp only [signal,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,factor]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hs : (size k z : ℂ) ≠ 0 := by exact_mod_cast (size_pos k hz).ne'
  field_simp

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
