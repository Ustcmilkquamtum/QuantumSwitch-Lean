import Accuracy.Lower.Frame.Guarantee
import Accuracy.Lower.Frame.PhysicalDiagram

/-!
# Testing the compressed cross operator

The entries are stored by the reference pair and the output pair.
Reshuffling those four indices gives precisely the usual observable
acting on the reference and output. This estimate is uniform in the
choice of observable and needs no factor from the input dimension.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {E : Type} [Fintype E] {C : Protocol k n}

def reshuffle (D : CMatrix (Pair k)) : CMatrix (Pair k) :=
  Matrix.of fun i j => D (i.1,j.1) (i.2,j.2)

def against (D : CMatrix (Pair k)) (f : Pair k → Pair k → ℂ) : ℂ :=
  ∑ i, ∑ j, D i j * f i j

theorem against_pair (D : CMatrix (Pair k)) (u v : Pair k → ℂ) :
    (∑ i, ∑ j, D i j * (conj (u (i.1,j.1)) * v (i.2,j.2))) =
      overlap u (reshuffle D *ᵥ v) := by
  simp only [overlap,Matrix.mulVec,dotProduct,reshuffle,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem against_rho (D : CMatrix (Pair k)) (K : E → CMatrix (Visible k)) (V : Basis k) :
    against D (rho K V) = test K (probe k 0 0) (probe k 0 1)
      ((detector 0 V 0)ᴴ * reshuffle D * detector 0 V 1) := by
  rw [test_compress]
  simp only [against,rho,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => against_pair D (readPair K 0 V 0 e) (readPair K 0 V 1 e)

namespace Location

variable [NeZero k] {A B : Location k n} {ε R : ℝ} {D : CMatrix (Pair k)}

theorem SimulatesPair.against_error (h : SimulatesPair C A B ε)
    (hR : 0 < R) (hD : Bound (R^2) (reshuffle D)) :
    ‖against D (rho (physicalKraus C (B.family A)) B.V) - against D (rho (ideal A B) B.V)‖ ≤
      R * (4 * ε) := by
  obtain ⟨Φ,hΦ,h⟩ := h
  have hb : Bound (R^2) ((detector 0 B.V 0)ᴴ * reshuffle D * detector 0 B.V 1) := by
    have he := (detector_bound 0 B.V 1).comp
      (hD.comp ((detector_bound 0 B.V 0).adjoint (by norm_num)) (by norm_num))
      (by positivity)
    rwa [one_mul,mul_one] at he
  rw [against_rho,against_rho]
  exact test_scaled h hΦ (ideal_map A B) (probe_weight 0 0) (probe_weight 0 1)
    (probe_orthogonal (by simp)) hR hb

end Location
end QuantumSwitch.Accuracy.Lower.Frame
