import Accuracy.Optimal.Precision.Control

/-!
# Propagation of an earlier mark through a later physical query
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

open Moments

namespace Transcript

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    {X Y M N : Register} (e : T ≃ S × Release k) (I : ADevice k K M N)
    (U : M → CMatrix S) (V : N → CMatrix T)

/-- Along every nonzero history edge, the old control acquires just one
new spectator. The simulator and the oracle matrices play no role here. -/
def Propagates : Prop :=
  ∀ r n f m, I (r,n) (f,m) ≠ 0 → V n = grow e (U m)

variable {e I U V}

omit [Fintype S] [DecidableEq S] [Fintype T] in
theorem Propagates.star (h : Propagates e I U V) :
    Propagates e I (fun m => (U m)ᴴ) (fun n => (V n)ᴴ) := by
  intro r n f m hne
  exact (congrArg Matrix.conjTranspose (h r n f m hne)).trans (grow_star _ _)

theorem Propagates.through (h : Propagates e I U V)
    (D : Env k K → Matrix Y X ℂ) :
    control Y V * rollout e D I = rollout e D I * control X U := by
  ext ⟨t,y,n⟩ ⟨s,x,m⟩
  rw [control_left,control_right]
  by_cases h0 : ∀ r f, I (r,n) (f,m) = 0
  · simp only [rollout_at,h0,mul_zero,zero_mul,Finset.sum_const_zero]
  push Not at h0
  obtain ⟨r,f,hne⟩ := h0
  simp only [h r n f m hne,rollout_at,grow_entry]
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,Matrix.one_apply,mul_ite,ite_mul,
    one_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm _ _

theorem Propagates.carries (h : Propagates e I U V)
    (D : Env k K → Matrix Y X ℂ) :
    Carries (control Y V) (control X U) (rollout e D I) := by
  refine ⟨h.through D,?_⟩
  rw [control_star,control_star]
  exact h.star.through D

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
