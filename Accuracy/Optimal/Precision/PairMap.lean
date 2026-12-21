import Accuracy.Optimal.Precision.PairPhysical

/-!
# The paired transition with a private memory

Each transition has a physical amplitude on the live comb and a
private amplitude on the inaccessible memory. Their common summed
index is precisely the pair of original channel environments.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 2048

variable {X Y M N L : Register}

def stitch (I : ADevice k K M N) (J : BDevice k K N L) :
    Matrix (Release k × L) ((Env k K × Env k K) × M) ℂ :=
  Matrix.of fun y x => ∑ n : N, J y.2 (x.1.2,n) * I (y.1,n) (x.1.1,x.2)

def firstPerm (k K : ℕ) (M : Register) :
    (Env k K × Env k K) × M ≃ (Env k K × M) × Env k K where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def secondPerm (k K : ℕ) (N : Register) :
    (Release k × N) × Env k K ≃ Release k × (Env k K × N) where
  toFun p := (p.1.1,p.2,p.1.2)
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stitch_iso {I : ADevice k K M N} {J : BDevice k K N L}
    (hI : Iᴴ * I = 1) (hJ : Jᴴ * J = 1) :
    (stitch I J)ᴴ * stitch I J = 1 := by
  have he : stitch I J =
      Iso.perm ((1 : CMatrix (Release k)) ⊗ₖ J) (Equiv.refl _) (secondPerm k K N) *
      Iso.perm (I ⊗ₖ (1 : CMatrix (Env k K))) (Equiv.refl _) (firstPerm k K M) := by
    ext ⟨r,l⟩ ⟨⟨e,f⟩,m⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [Iso.perm,firstPerm,secondPerm,Matrix.one_apply,ite_mul,mul_ite,
      Finset.sum_ite_irrel,stitch]
  rw [he]
  exact Iso.chain (Iso.perm_iso (Iso.left _ hJ) _ _) (Iso.perm_iso (Iso.right _ hI) _ _)

section Rearrange

variable {Z D E F : Type} [Fintype Z] [Fintype D] [Fintype E] [Fintype F]

theorem collect_pair (A : Z → E → ℂ) (B : Z → F → ℂ)
    (I : D → E → ℂ) (J : D → F → ℂ) :
    (∑ p : Z × D, (∑ f, B p.1 f * J p.2 f) * (∑ e, A p.1 e * I p.2 e)) =
      ∑ q : E × F, (∑ z, B z q.2 * A z q.1) * (∑ d, J d q.2 * I d q.1) := by
  have h (p : Z × D) :
      (∑ f, B p.1 f * J p.2 f) * (∑ e, A p.1 e * I p.2 e) =
        ∑ q : E × F, (B p.1 q.2 * A p.1 q.1) * (J p.2 q.2 * I p.2 q.1) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

end Rearrange

namespace Round

variable (P : Round (Device k K) X Y)

def interaction (A B : Box k K) (I : ADevice k K M N) (J : BDevice k K N L) :
    Matrix (Release k × Y × L) (X × M) ℂ :=
  Matrix.of fun p q => ∑ z : Env k K × Env k K,
    P.apply (A z.1) (B z.2) p.2.1 q.1 * stitch I J (p.1,p.2.2) (z,q.2)

variable [NeZero k] [NeZero K]

theorem execute_interaction (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (I : ADevice k K M N) (J : BDevice k K N L) :
    (P.route F.T (boxB F) I J).execute G O F.VA =
      P.interaction (boxA G O F) (boxB F) I J := by
  ext ⟨r,y,l⟩ ⟨x,m⟩
  rw [Route.execute, Matrix.of_apply]
  rw [← (P.finishPerm N).symm.sum_comp]
  have he (z : (Port k K × P.R) × N) :
      (P.route F.T (boxB F) I J).finish (y,l) ((P.finishPerm N).symm z) *
        (P.route F.T (boxB F) I J).openA G O F.VA (r,(P.finishPerm N).symm z) (x,m) =
        (∑ f, P.secondCall (boxB F) f y z.1 * J l (f,z.2)) *
          ∑ e, P.firstCall (boxA G O F) e z.1 x * I (r,z.2) (e,m) := by
    rcases z with ⟨⟨⟨a,s,i⟩,u⟩,n⟩
    change P.afterB (boxB F) J (y,l) ((a,s,u,n),i) *
      (P.route F.T (boxB F) I J).openA G O F.VA (r,(a,s,u,n),i) (x,m) = _
    rw [P.afterB_entry,P.open_physical]
  simp only [he]
  exact collect_pair (fun z e => P.firstCall (boxA G O F) e z x)
    (fun z f => P.secondCall (boxB F) f y z)
    (fun n e => I (r,n) (e,m)) (fun n f => J l (f,n))

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
