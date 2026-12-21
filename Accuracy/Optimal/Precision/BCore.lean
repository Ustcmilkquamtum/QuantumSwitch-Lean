import Accuracy.Optimal.Precision.BProbe

/-!
# Exact same-position pullbacks before input resetting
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

namespace World

variable (F : Frames k K) (Q : CMatrix (Fin k)) (c d : Bit) (l m : Pair k)

def scaleB : ℂ :=
  (2:ℂ)⁻¹ * (k:ℂ)⁻¹ * traceRatio Q * (Q * columnUnit m * Q) m.1 m.2

theorem bearing_B :
    pull (coreB F) (alter (bearing Q c d l m) (dCoreB (B K) F c d m)) =
      scaleB Q m • boost 1 c d (fun _ => columnUnit l) := by
  change pull (coreB F) (alter _ (flashB F (payloadB k K) (every K) 1 c d m)) = _
  rw [alter_flashB]
  ext ⟨a,s,i,x⟩ ⟨b,t,j,y⟩
  rw [flashB_pull,bearing_payload]
  simp only [boost,focus,every,atGroup,true_and,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs with h h'
  · rcases h with ⟨⟨ht,hj⟩,ha,hs,hi⟩
    subst t; subst j; subst a; subst s; subst i
    simp only [bearing,Matrix.smul_apply,smul_eq_mul,move,Matrix.of_apply,xy,one_ne_zero,
      and_self,ite_true,ite_false,Matrix.kroneckerMap_apply,coeff,conj_bell,scaleB]
    rw [show bell 2 * bell 2 = (2:ℂ)⁻¹ by simpa using bell_sq 2]
    ring
  all_goals grind

theorem boost_fixed (M : Tag K → CMatrix (Fin k)) (b : Bit)
    (u v : Tag K) (s i t j : Bit) (x y : Fin k) :
    boost b c d M (u,s,i,x) (v,t,j,y) =
      if u = v ∧ s = b ∧ t = b ∧ i = c ∧ j = d then M u x y else 0 := rfl

theorem bearing_T (a : Tag K) (p : Pair k) :
    pull (coreB F) (alter (bearing Q c d l m) (dCoreB (T a) F c d p)) =
      ((k:ℂ)⁻¹ * traceRatio Q * columnUnit l p.1 p.2) •
      boost 0 c d (fun b => if b = a then Q * columnUnit m * Q else 0) := by
  change pull (coreB F) (alter _ (flashB F (payloadB k K) (fun b => b = a) 0 c d p)) = _
  rw [alter_flashB]
  ext ⟨u,s,i,x⟩ ⟨v,t,j,y⟩
  rw [flashB_pull,bearing_payload]
  split
  next h =>
    change (v = a ∧ 0 = t ∧ d = j) ∧ u = v ∧ s = 0 ∧ i = c at h
    rcases h with ⟨⟨hv,ht,hj⟩,hu,hs,hi⟩
    subst t; subst j; subst v; subst u; subst s; subst i
    simp [bearing,Matrix.smul_apply,move,xy,coeff,boost,atGroup]
    ring
  next h =>
    change ¬ ((v = a ∧ 0 = t ∧ d = j) ∧ u = v ∧ s = 0 ∧ i = c) at h
    rw [Matrix.smul_apply,smul_eq_mul,boost_fixed,mul_zero]
    split
    next g =>
      have ha : u ≠ a := by grind
      simp [ha]
    next => simp

theorem cancel_core [NeZero k] (ht : Q.trace ≠ 0) :
    (k:ℂ)⁻¹ • (∑ m, pull (coreB F) (alter (bearing Q c d l m) (dCoreB (B K) F c d m))) =
    pull (coreB F) (dCoreB (U K) F c d l) := by
  change _ = pull _ (rise F c d l)
  simp only [bearing_B,← Finset.sum_smul,smul_smul,rise_pull]
  congr 1
  unfold scaleB
  rw [← Finset.mul_sum]
  calc
    _ = (2:ℂ)⁻¹ * ((k:ℂ)⁻¹ * (k:ℂ)⁻¹ * traceRatio Q *
        (∑ m : Pair k, (Q * columnUnit m * Q) m.1 m.2)) := by ring
    _ = _ := by rw [traceRatio_pull ht,mul_one]

end World

end QuantumSwitch.Accuracy.Optimal.Precision
