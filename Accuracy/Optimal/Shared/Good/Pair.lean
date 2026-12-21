import Accuracy.Optimal.Shared.Good.Spool

/-! # Two ordered operations and a complete word of private inputs -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

variable {K : ℕ} {M N L : Register}

theorem stitch_le {I : ADevice k K M N} {J : BDevice k K N L}
    {W : CMatrix M} {U : CMatrix N} {V : CMatrix L} {A : CMatrix (Release k)}
    (ha : 0 ≤ A)
    (hi : Iso.back I (A ⊗ₖ U) ≤ (1 : CMatrix (Env k K)) ⊗ₖ W)
    (hj : Iso.back J V ≤ (1 : CMatrix (Env k K)) ⊗ₖ U) :
    Iso.back (stitch I J) (A ⊗ₖ V) ≤ (1 : CMatrix (PairEnv k K)) ⊗ₖ W := by
  let e := secondPerm k K N
  let f := firstPerm k K M
  have he : stitch I J =
      Iso.perm ((1 : CMatrix (Release k)) ⊗ₖ J) (Equiv.refl _) e *
      Iso.perm (I ⊗ₖ (1 : CMatrix (Env k K))) (Equiv.refl _) f := by
    ext ⟨r,l⟩ ⟨⟨a,b⟩,m⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [Iso.perm,e,f,firstPerm,secondPerm,Matrix.one_apply,ite_mul,mul_ite,
      Finset.sum_ite_irrel,stitch]
  have hU : Iso.perm (A ⊗ₖ ((1 : CMatrix (Env k K)) ⊗ₖ U)) e e =
      Iso.perm ((A ⊗ₖ U) ⊗ₖ (1 : CMatrix (Env k K))) (Equiv.refl _) (Equiv.refl _) := by
    ext i j
    simp [Iso.perm,e,secondPerm,mul_assoc,mul_comm,mul_left_comm]
  have hW : Iso.perm (((1 : CMatrix (Env k K)) ⊗ₖ W) ⊗ₖ (1 : CMatrix (Env k K))) f f =
      (1 : CMatrix (PairEnv k K)) ⊗ₖ W := by
    ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
    simp [Iso.perm,f,firstPerm,Matrix.one_apply,ite_and,ite_mul,mul_ite]
    split_ifs <;> rfl
  have hV : A ⊗ₖ V = Iso.perm (A ⊗ₖ V) (Equiv.refl _) (Equiv.refl _) := rfl
  rw [he,Iso.back_comp,hV,Iso.back_perm,Iso.back_kronecker,
    show Iso.back (1 : CMatrix (Release k)) A = A by simp [Iso.back]]
  apply (Iso.back_mono _ (Iso.perm_mono _ (Iso.left_mono ha hj))).trans
  rw [hU,Iso.back_perm,Iso.back_kronecker,Iso.back_one (by simp),← hW]
  exact Iso.perm_mono _ (Iso.right_mono hi zero_le_one)

variable (P : Recording k K q) (A : CMatrix (Release k))
  (W : ∀ t, CMatrix (P.live t)) (V : ∀ s, CMatrix (P.mid s))

structure Ledger : Prop where
  pos : 0 ≤ A
  a : ∀ s, Iso.back (P.A s) (A ⊗ₖ V s) ≤ (1 : CMatrix (Env k K)) ⊗ₖ W s.castSucc
  b : ∀ s, Iso.back (P.B s) (W s.succ) ≤ (1 : CMatrix (Env k K)) ⊗ₖ V s

variable {P A W V}

theorem Ledger.spool_le (H : Ledger P A W V) (t : Fin (q+1)) :
    Iso.back (P.spool t) (power t.val A ⊗ₖ W t) ≤ (1 : CMatrix (History k K t.val)) ⊗ₖ W 0 := by
  induction t using Fin.induction with
  | zero =>
    let e := eraseEmpty (P.live 0) (Release k)
    let f := eraseEmpty (P.live 0) (PairEnv k K)
    have he : power 0 A ⊗ₖ W 0 = Iso.perm (W 0) e e := by
      ext i j
      simp [power,Words.tensor_entry,Iso.perm,e,eraseEmpty]
    change Iso.back (Iso.perm (1 : CMatrix (P.live 0)) e f) (power 0 A ⊗ₖ W 0) ≤ _
    rw [he,Iso.back_perm,show Iso.back (1 : CMatrix (P.live 0)) (W 0) = W 0 by simp [Iso.back]]
    apply le_of_eq
    ext ⟨x,i⟩ ⟨y,j⟩
    change W 0 i j = (1 : CMatrix (Precision.Path (PairEnv k K) 0)) x y * W 0 i j
    rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim x y),one_mul]
  | succ s ih =>
    rw [Recording.spool_succ]
    exact extend_le _ _ H.pos ih (stitch_le H.pos (H.a s) (H.b s))

end QuantumSwitch.Accuracy.Optimal.Shared.Good
