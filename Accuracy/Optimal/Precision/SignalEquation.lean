import Accuracy.Optimal.Precision.RotatedProbe

/-!
# Exact identity for one marked test on the rotated reference states
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open Moments Shared

variable {q R : ℕ}

namespace Recording

variable (P : Recording k K q) (d : P.live 0)

theorem endpoint_store {E : Register} (A : CMatrix (Pair k))
    (u : Open k K q E (Pair k) → ℂ) :
    P.store d (endpoint A u) = P.pin E 1 A *ᵥ P.store d u := by
  funext ⟨t,m,e,p⟩
  simp [store,endpoint,pin,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem rotate_store (C : Circuit k K (2*q)) (O : Angles k K) (B : ℝ) (a : Tag K)
    (u v : Vector C) (s : Fin q) :
    overlap (P.store d (endpoint (orient O a 0) u))
        (P.transfer C.env B s *ᵥ P.store d (endpoint (orient O a 1) v)) =
      ∑ p, ∑ r, Pin.read C u v p r
        (P.witness d (markSite s K B ((O a.1).val * unit p r * (O a.2).valᴴ))) := by
  rw [endpoint_store (E := C.env),endpoint_store (E := C.env)]
  have he {X : Type} [Fintype X] (A D T : CMatrix X) (f g : X → ℂ) :
      overlap (A *ᵥ f) (T *ᵥ D *ᵥ g) = overlap f ((Aᴴ * T * D) *ᵥ g) := by
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,adjoint_pair Aᴴ,
      Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec]
  rw [he,P.rotate_transfer C.env O B a s]
  simp only [Matrix.sum_mulVec,overlap_sum_right]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
    Pin.store C u v p r P d _

end Recording

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (u v : Vector C)

def oneSignal (a : Tag K) (s : Fin q) :=
  overlap ((S.campaign a).store (S.start a) u)
    ((S.campaign a).transfer C.env S.B s *ᵥ (S.campaign a).store (S.start a) v)

theorem oneSignal_average (s : Fin q) :
    ∑ a, S.oneSignal C (endpoint (orient S.O a 0) u) (endpoint (orient S.O a 1) v) a s =
      (K:ℂ)^2 * ∑ p, ∑ r, between C u v p r (lone (timeA s) (adjust S.G p r)) := by
  have he (a : Tag K) := (S.campaign a).rotate_store (S.start a) C S.O S.B a u v s
  simp only [oneSignal,he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm (a : Tag K) :
      markSite s K S.B ((S.O a.1).val * unit p r * (S.O a.2).valᴴ) =
        kernel (S.marked s p r a) := (atSite_lone _ _).symm
  simp only [hm,← map_sum,S.aggregate,map_smul,smul_eq_mul]
  rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
