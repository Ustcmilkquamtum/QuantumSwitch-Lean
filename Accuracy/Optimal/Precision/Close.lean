import Accuracy.Optimal.Precision.Storage

/-!
# Recovering the decoded outputs from a moment chain

The final operation and decoder use only the external memory. They
can therefore be included in a measurement on the complement of
the released tape.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {q : ℕ} {C : Circuit k K (2*q)} {Z : Type}
namespace Experiment

variable (S : Experiment C) (R : Recording k K q)

def finish (L : Matrix Z (External k K) ℂ) :
    Matrix (R.End × C.env × Z) (S.deck.live (Fin.last q) × R.End) ℂ :=
  Iso.perm ((1 : CMatrix R.End) ⊗ₖ Iso.expose (fun e => L * S.deck.last e))
    (Equiv.refl _) (Equiv.prodComm _ _)

theorem finish_bound [Fintype Z] {L : Matrix Z (External k K) ℂ} (hL : Bound 1 L) :
    Bound 1 (S.finish R L) := by
  have he : Iso.expose (fun e => L * S.deck.last e) =
      ((1 : CMatrix C.env) ⊗ₖ L) * Iso.expose S.deck.last := by
    ext ⟨e,z⟩ y
    simp [Iso.expose, Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  have hm : Bound 1 (Iso.expose (fun e => L * S.deck.last e)) := by
    rw [he]
    simpa only [mul_one] using
      (iso_bound (Iso.expose_iso S.deck.last_iso)).comp (hL.tensor_left (Z := C.env)) (by norm_num)
  exact (hm.tensor_left (Z := R.End)).permute (Equiv.prodComm _ _) (Equiv.refl _)

theorem finish_entry (L : Matrix Z (External k K) ℂ)
    (u : Tape k q × S.deck.live (Fin.last q) × R.End → ℂ)
    (r : Tape k q) (l : R.End) (e : C.env) (z : Z) :
    (((1 : CMatrix (Tape k q)) ⊗ₖ S.finish R L) *ᵥ u) (r,l,e,z) =
      ((L * S.deck.last e) *ᵥ fun y => u (r,y,l)) z := by
  simp [finish,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Iso.perm,
    Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel,Iso.expose]

variable [NeZero k] [NeZero K] (d : R.live 0)

theorem run_expansion (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (p : Trial K) (r : Tape k q) (y : S.deck.live (Fin.last q)) (l : R.End) :
    (R.chain S.deck G O F (S.start R d p)).run F.VA (r,y,l) =
      ∑ h : Fin (2*q) → Env k K, R.write d (r,l) h *
        S.deck.ray (fun _ => boxA G O F) (fun _ => boxB F)
        (S.deck.first *ᵥ input k p) (Fin.last q) (pairs _ q h) y := by
  refine (R.raw_expansion S.deck (fun V => boxA G O {F with VA := V})
    (fun _ => boxB F) d (S.deck.first *ᵥ input k p) F.VA (Fin.last q) r y l).trans ?_
  erw [← (pairs (Env k K) q).sum_comp]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem stored_decode (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (p : Trial K) (L : Matrix Z (External k K) ℂ) :
    R.store d (decode (source C G O F) p L) =
      ((1 : CMatrix (Tape k q)) ⊗ₖ S.finish R L) *ᵥ
        (R.chain S.deck G O F (S.start R d p)).run F.VA := by
  funext ⟨r,l,e,z⟩
  erw [finish_entry]
  let paths := fun h : Fin (2*q) → Env k K =>
    S.deck.ray (fun _ => boxA G O F) (fun _ => boxB F)
      (S.deck.first *ᵥ input k p) (Fin.last q) (pairs _ q h)
  have hs : (fun y => (R.chain S.deck G O F (S.start R d p)).run F.VA (r,y,l)) =
      ∑ h : Fin (2*q) → Env k K, R.write d (r,l) h • paths h := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact S.run_expansion R d G O F p r y l
  erw [hs,Matrix.mulVec_sum]
  simp only [Recording.store,decode,Finset.sum_apply,Matrix.mulVec_smul,
    Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mulVec_mulVec]
  exact congrArg (fun v => R.write d (r,l) h * (L *ᵥ v) z) (S.ray_source p G O F h e).symm

end Experiment

end QuantumSwitch.Accuracy.Optimal.Precision
