import Accuracy.Optimal.Moderate.Protocol
import Accuracy.Lower.Frame.VisibleError

/-!
# A visible cross test with the returned registers exchanged

Both physical controls use copy zero. The exchange on the control-one
side gives the reshuffling needed for the common Gaussian factor.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {E : Type} [Fintype E] {C : Protocol k n}

def cross (K : E → CMatrix (Visible k)) (U V : Basis k) (m u : Pair k) : ℂ :=
  ∑ e, conj (readPair K 0 V 0 e (m.1,u.1)) * readPair K 1 U 0 e (u.2,m.2)

theorem against_cross (D : CMatrix (Pair k)) (K : E → CMatrix (Visible k)) (U V : Basis k) :
    against D (cross K U V) = test K (probe k 0 0) (probe k 1 0)
      ((detector 0 V 0)ᴴ * reshuffle D * reverseDetector 1 U 0) := by
  rw [test_compress]
  simp only [against,cross,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ =>
    against_pair D (readPair K 0 V 0 e) (fun r => readPair K 1 U 0 e r.swap)

variable [NeZero k] {p ε R : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1} {A B : Location k n}

theorem cross_ideal (hp : 0 ≤ p) (A B : Location k n) (m u : Pair k) :
    cross (ideal p A B) A.V B.V m u =
      (p : ℂ) * ((k : ℂ)⁻¹)^3 * ∑ x, ∑ y,
        A.G.Z (m.1,y) (x,m.2) * conj (B.G.Z (u.2,x) (y,u.1)) := by
  simp only [cross,ideal_zero,ideal_one]
  exact chain_cross hp A.G B.G m.1 m.2 u.1 u.2

theorem Correct.visible (h : Correct C hp hu A B ε)
    (hR : 0 < R) {D : CMatrix (Pair k)} (hD : Bound (R^2) (reshuffle D)) :
    ‖against D (cross (physicalKraus C (fills p A B)) A.V B.V) -
      against D (cross (ideal p A B) A.V B.V)‖ ≤ R * (4 * ε) := by
  obtain ⟨Φ,hΦ,h⟩ := h
  have hb : Bound (R^2) ((detector 0 B.V 0)ᴴ * reshuffle D * reverseDetector 1 A.V 0) := by
    have he := (reverseDetector_bound 1 A.V 0).comp
      (hD.comp ((detector_bound 0 B.V 0).adjoint (by norm_num)) (by norm_num))
      (by positivity)
    rwa [one_mul,mul_one] at he
  rw [against_cross,against_cross]
  exact test_scaled h hΦ (ideal_map hp hu A B) (probe_weight 0 0) (probe_weight 1 0)
    (probe_orthogonal (by simp)) hR hb

end QuantumSwitch.Accuracy.Optimal.Moderate
