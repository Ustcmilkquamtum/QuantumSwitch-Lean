import Accuracy.Optimal.Precision.Batch
import Accuracy.Optimal.Precision.Reindex
import Accuracy.Optimal.Moments.Blocks

/-!
# One physical A emission with arbitrary live memory

The preprocessor includes the code retraction, the link inverse,
and all ordinary pre-query gates. A private instrument can couple
the raw A environment to its separate memories. Its released test
register is kept outside the visible frame and the postprocessor.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

open scoped Kronecker
open Moments

set_option synthInstance.maxSize 512

abbrev Hide (K : ℕ) (N : Register) := Tag K × Fin 4 × N
abbrev Rear (k K : ℕ) (N : Register) := Hide K N × Data k
abbrev Front (k K : ℕ) (N : Register) := Release k × Rear k K N
abbrev Instrument (k : ℕ) (M N : Register) := Matrix (Release k × N) (Raw k × M) ℂ

structure Route (k K : ℕ) (X Y M N : Register) where
  start : Matrix (Code k K × M) X ℂ
  collect : Instrument k M N
  finish : Matrix Y (Rear k K N) ℂ

namespace Route

variable {X Y M N : Register} (W : Route k K X Y M N)

structure Ready : Prop where
  start : W.startᴴ * W.start = 1
  collect : W.collectᴴ * W.collect = 1
  finish : W.finishᴴ * W.finish = 1

def reorder (k K : ℕ) (N : Register) :
    Front k K N ≃ (Release k × N) × Port k K where
  toFun p := ((p.1,p.2.1.2.2),p.2.1.1,p.2.1.2.1,p.2.2)
  invFun p := (p.1.1,(p.2.1,p.2.2.1,p.1.2),p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def gather (k K : ℕ) (M : Register) :
    (Raw k × Port k K) × M ≃ (Raw k × M) × Port k K where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def apparatus : Matrix (Front k K N) ((Raw k × Port k K) × M) ℂ :=
  Iso.perm (W.collect ⊗ₖ (1 : CMatrix (Port k K))) (reorder k K N) (gather k K M)

def openA (G : Geometry k) (O : Angles k K) (V : Basis k) :
    Matrix (Front k K N) X ℂ :=
  W.apparatus * (Iso.expose (coreA G O V) ⊗ₖ (1 : CMatrix M)) * W.start

abbrev slot (G : Geometry k) (O : Angles k K) : Slot k X Y where
  H := Register.of (Hide K N)
  active h := h.2.1 = 0
  pre := W.openA G O 1
  post := W.finish

theorem apparatus_iso (h : W.Ready) : W.apparatusᴴ * W.apparatus = 1 :=
  Iso.perm_iso (Iso.right _ h.collect) _ _

theorem openA_iso [NeZero k] (h : W.Ready) (G : Geometry k) (O : Angles k K)
    (V : Basis k) : (W.openA G O V)ᴴ * W.openA G O V = 1 :=
  Iso.chain (Iso.chain (W.apparatus_iso h)
    (Iso.right _ (Iso.expose_iso (coreA_isometry G O V)))) h.start

theorem slot_iso [NeZero k] (h : W.Ready) (G : Geometry k) (O : Angles k K) :
    (W.slot G O).Isometric := ⟨W.openA_iso h _ _ _,h.finish⟩

theorem apparatus_entry (r : Release k) (a : Tag K) (s : Fin 4) (n : N)
    (i : Data k) (u : Code k K) (m : M) (A : Active k K) :
    (W.apparatus * (Iso.expose A ⊗ₖ (1 : CMatrix M))) (r,(a,s,n),i) (u,m) =
      ∑ e : Raw k, W.collect (r,n) (e,m) * A e (a,s,i) u := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [apparatus,Iso.perm,reorder,gather,Iso.expose,Matrix.one_apply, mul_ite,ite_mul]

theorem openA_entry (G : Geometry k) (O : Angles k K) (V : Basis k)
    (r : Release k) (a : Tag K) (s : Fin 4) (n : N) (i : Data k) (x : X) :
    W.openA G O V (r,(a,s,n),i) x =
      ∑ u : Code k K, ∑ m : M,
        (∑ e : Raw k, W.collect (r,n) (e,m) * coreA G O V e (a,s,i) u) *
          W.start (u,m) x := by
  rw [openA,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [apparatus_entry]

end Route

end QuantumSwitch.Accuracy.Optimal.Precision
