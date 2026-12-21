import Accuracy.Optimal.Precision.BoxMotion

/-!
# Correcting the A derivative by the inverse links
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

variable [NeZero k] [NeZero K]

theorem install_zero_left (M : CMatrix (Code k K)) : install 0 M = 0 := by
  funext e
  simp [install]

def through (A : Active k K) : CMatrix (Code k K) →ₗ[ℂ] Box k K where
  toFun := install A
  map_add' M N := by funext e; simp [install,Matrix.mul_add,Matrix.add_mul]
  map_smul' a M := by funext e; simp [install,Matrix.mul_smul,Matrix.smul_mul]

def mixed (A : Box k K) : Box k K →ₗ[ℂ] CMatrix (Port k K) where
  toFun B := innerStep (T := Device k K) A B
  map_add' M N := by simp [innerStep,Matrix.mul_add,Finset.sum_add_distrib]
  map_smul' a M := by simp [innerStep,Finset.smul_sum]

theorem install_zero_right (M : Active k K) : install M 0 = 0 := by
  funext e
  simp [install]

namespace World

variable (G : Geometry k) (O : Angles k K) (F : Frames k K)
  (c d : Bit) (p : Pair k)

theorem local_A : dA (A K) G O F c d p = install (flashA G O F.VA c d p) (twist F.T) := by
  have he : kick (A K) c d p = 0 := by ext u v; simp [kick,A,T]
  simp [dA,dCoreA,dTwist,he,install_zero_right]

theorem local_T (a : Tag K) : dA (T a) G O F c d p =
    through (coreA G O F.VA) (-(kick (T a) c d p * twist F.T)) := by
  rw [dA,dCoreA,ite_eq_right (show T a ≠ A K by simp [T,A]),install_zero_left,zero_add]
  rfl

theorem local_else (l : Label K) (ha : l ≠ A K) (ht : ∀ a, l ≠ T a) :
    dA l G O F c d p = 0 := by
  have he : kick l c d p = 0 := by ext u v; simp [kick,ht]
  simp [dA,dCoreA,ha,dTwist,he,install_zero_left,install_zero_right]

def fixedA : Box k K :=
  dA (A K) G O F c d p +
    ∑ a, ∑ r : Pair k, energy G O c d p a r.1 r.2 • dA (T a) G O F c d r

def fixedB : Box k K :=
  dB (A K) F c d p +
    ∑ a, ∑ r : Pair k, energy G O c d p a r.1 r.2 • dB (T a) F c d r

theorem fixedA_eq : fixedA G O F c d p =
    install (flashA G O F.VA c d p) (twist F.T) -
      install (coreA G O F.VA) (boost 1 c d (energy G O c d p) * twist F.T) := by
  rw [fixedA,local_A,sub_eq_add_neg]
  simp only [local_T,map_neg,smul_neg,Finset.sum_neg_distrib,← map_smul,
    ← map_sum,← Matrix.smul_mul,← Matrix.sum_mul,weighted_kick]
  rfl

theorem fixedA_blind :
    mixed (boxA G O F) (fixedA G O F c d p) = 0 := by
  rw [fixedA_eq,map_sub]
  have hp : pull (coreA G O F.VA) (coreA G O F.VA) = 1 := coreA_isometry _ _ _
  simp only [mixed,LinearMap.coe_mk,AddHom.coe_mk,boxA,install_pull,flashA_pull,hp,
    Matrix.one_mul,Matrix.mul_assoc,sub_self]

theorem dB_A : dB (A K) F c d p = 0 := by
  have hd : dCoreB (A K) F c d p = 0 := rfl
  rw [dB,hd,install_zero_left]

theorem dB_dark (a : Tag K → Prop) [DecidablePred a] (b : Bit) (h : c ≠ d) :
    mixed (boxB F) (install (flashB F (payloadB k K) a b c d p) 1) = 0 :=
  install_zero _ _ _ _ (flashB_zero _ _ _ _ _ _ h)

theorem fixedB_blind (h : c ≠ d) : mixed (boxB F) (fixedB G O F c d p) = 0 := by
  rw [fixedB,dB_A,zero_add,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_smul,show mixed (boxB F) (dB (T a) F c d r) = 0 from
    dB_dark F c d r (fun b => b = a) 0 h,smul_zero]

theorem answer_B_blind (h : c ≠ d) : mixed (boxB F) (dB (B K) F c d p) = 0 :=
  dB_dark F c d p (every K) 1 h

end World

end QuantumSwitch.Accuracy.Optimal.Precision
