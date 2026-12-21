import Accuracy.Optimal.Precision.PlanBlind

/-!
# History-controlled operations on both release tapes

The controls act on the explicit transcript and are diagonal on the
helper and comb memories.  No choice of basis for a helper subspace is
needed when the control depends only on the ticket history.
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

variable {S T M Y : Type} [DecidableEq M] [DecidableEq Y]

def control (Y : Type) [DecidableEq Y] (U : M → CMatrix S) :
    CMatrix (S × Y × M) :=
  Matrix.of fun v u => if v.2 = u.2 then U v.2.2 v.1 u.1 else 0

theorem control_entry (U : M → CMatrix S) (v u : S × Y × M) :
    control Y U v u = if v.2 = u.2 then U v.2.2 v.1 u.1 else 0 := rfl

theorem control_star (U : M → CMatrix S) :
    (control Y U)ᴴ = control Y (fun m => (U m)ᴴ) := by
  ext ⟨s,y,m⟩ ⟨t,z,n⟩
  by_cases h : (y,m) = (z,n)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [control]
  · simp only [Matrix.conjTranspose_apply,control_entry,ite_eq_right h,ite_eq_right (Ne.symm h),star_zero]

theorem control_id [DecidableEq S] :
    control Y (fun _ : M => (1 : CMatrix S)) = 1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : i = j <;> simp [control,Matrix.one_apply,h]

section

variable [Fintype S] [Fintype Y] [Fintype M]

theorem control_left (U : M → CMatrix S) (W : Matrix (S × Y × M) T ℂ)
    (v : S × Y × M) (u : T) :
    (control Y U * W) v u = ∑ t, U v.2.2 v.1 t * W (t,v.2) u := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type (α₁ := S) (α₂ := Y × M),
    control_entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem control_right (U : M → CMatrix S) (W : Matrix T (S × Y × M) ℂ)
    (v : T) (u : S × Y × M) :
    (W * control Y U) v u = ∑ t, W v (t,u.2) * U u.2.2 t u.1 := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type (α₁ := S) (α₂ := Y × M),
    control_entry,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem control_mul (U V : M → CMatrix S) :
    control Y U * control Y V = control Y (fun m => U m * V m) := by
  ext ⟨a,y,m⟩ ⟨b,z,n⟩
  rw [control_left]
  by_cases h : (y,m) = (z,n)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [control,Matrix.mul_apply]
  · simp only [control_entry,ite_eq_right h,mul_zero,Finset.sum_const_zero]

theorem control_apply (U : M → CMatrix S) (v : S × Y × M → ℂ) (z : S × Y × M) :
    (control Y U *ᵥ v) z = (U z.2.2 *ᵥ fun i => v (i,z.2)) z.1 := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type (α₁ := S) (α₂ := Y × M),
    control_entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end

variable (e : T ≃ S × Release k)

/-- Extend a previous transcript operation by the identity on the fresh outcome. -/
def grow (U : CMatrix S) : CMatrix T :=
  Iso.perm (U ⊗ₖ (1 : CMatrix (Release k))) e e

theorem grow_entry (U : CMatrix S) (x y : T) :
    grow e U x y = U (e x).1 (e y).1 * (1 : CMatrix (Release k)) (e x).2 (e y).2 := rfl

theorem grow_star (U : CMatrix S) : (grow e U)ᴴ = grow e Uᴴ := by
  ext x y
  have h : star ((1 : CMatrix (Release k)) (e y).2 (e x).2) =
      (1 : CMatrix (Release k)) (e x).2 (e y).2 :=
    congrArg (fun A : CMatrix (Release k) => A (e x).2 (e y).2) Matrix.conjTranspose_one
  rw [Matrix.conjTranspose_apply,grow_entry,grow_entry,star_mul,h,
    Matrix.conjTranspose_apply,mul_comm]

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
