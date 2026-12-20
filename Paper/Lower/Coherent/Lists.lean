import Paper.Lower.Coherent.Readout
import Paper.Lower.Environment.Disjoint

/-!
# A pair of disjoint lists as one block of record coordinates
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open Reverse

variable {N m n : ℕ} {E K R : Type}

abbrev Log (N : ℕ) (E K : Type) := (Fin N → E) × K

structure Lists (N m n : ℕ) where
  left : Fin m ↪o Fin N
  right : Fin n ↪o Fin N
  sep : ∀ i j, left i ≠ right j

namespace Lists

variable (L : Lists N m n)

def fill (z : Log N E K) (a : Words m E) (b : Words n E) : Log N E K :=
  (overwrite L.left.toEmbedding (overwrite L.right.toEmbedding z.1 b) a,z.2)

theorem fill_left (z : Log N E K) (a : Words m E) (b : Words n E) :
    (L.fill z a b).1 ∘ L.left = a := funext fun i => overwrite_in _ _ _ i

theorem fill_right (z : Log N E K) (a : Words m E) (b : Words n E) :
    (L.fill z a b).1 ∘ L.right = b := by
  rw [fill]
  change overwrite L.left.toEmbedding (overwrite L.right.toEmbedding z.1 b) a ∘ L.right = b
  rw [Environment.disjoint_get L.left L.right L.sep]
  exact funext fun i => overwrite_in _ _ _ i

theorem fill_get (z : Log N E K) : L.fill z (z.1 ∘ L.left) (z.1 ∘ L.right) = z := by
  change (overwrite L.left.toEmbedding
    (overwrite L.right.toEmbedding z.1 (z.1 ∘ L.right.toEmbedding))
    (z.1 ∘ L.left.toEmbedding),z.2) = z
  rw [overwrite_self,overwrite_self]

theorem fill_fill (z : Log N E K) (a c : Words m E) (b d : Words n E) :
    L.fill (L.fill z a b) c d = L.fill z c d := by
  simp only [fill,Environment.disjoint_put L.left L.right L.sep,overwrite_last]

def block : Block (Log N E K) (Words m E × Words n E) where
  get z := (z.1 ∘ L.left,z.1 ∘ L.right)
  put z x := L.fill z x.1 x.2
  get_put z _ := Prod.ext (L.fill_left z _ _) (L.fill_right z _ _)
  put_get z := L.fill_get z
  put_put z _ _ := L.fill_fill z _ _ _ _

abbrev Outside (K : Type) (d : E) :=
  {z : Log N E K // L.block.get z = ((fun _ => d),(fun _ => d))}

def outside (d : E) (o : Log N E K) : L.Outside K d :=
  (L.block.splitAt ((fun _ => d),(fun _ => d)) o).1

theorem outside_fill (d : E) (s : L.Outside K d) (a : Words m E) (b : Words n E) :
    L.outside d (L.fill s.val a b) = s := by
  exact congrArg Prod.fst ((L.block.splitAt ((fun _ => d),(fun _ => d))).apply_symm_apply
    (s,a,b))

theorem fill_outside (d : E) (o : Log N E K) :
    L.fill (L.outside d o).val (o.1 ∘ L.left) (o.1 ∘ L.right) = o :=
  (L.block.splitAt ((fun _ => d),(fun _ => d))).symm_apply_apply o

theorem fill_injective (d : E) {A B : Type} (a : A ↪ Words m E) (b : B ↪ Words n E) :
    Injective (fun z : L.Outside K d × A × B => L.fill z.1.val (a z.2.1) (b z.2.2)) := by
  rintro ⟨s,x,y⟩ ⟨t,u,v⟩ h
  change L.fill s.val (a x) (b y) = L.fill t.val (a u) (b v) at h
  have hs := congrArg (L.outside d) h
  have hx := congrArg (fun z => z.1 ∘ L.left) h
  have hy := congrArg (fun z => z.1 ∘ L.right) h
  simp only [outside_fill,fill_left,fill_right,EmbeddingLike.apply_eq_iff_eq] at hs hx hy
  rw [hs,hx,hy]

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
