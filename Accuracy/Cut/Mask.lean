import Accuracy.Cut.Existence
import QuantumSwitch.Channels.Words
import QuantumSwitch.Circuits.Multilinear

/-! # Purified histories with an explicit private register for each erased input -/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut

structure Trial (T I : Type) where
  data : CMatrix T
  extra : CMatrix T
  loss : I → CMatrix T

/-- An erasure history records the type of each call but leaves the
letters of the private loss registers unmeasured. -/
inductive Path (T : Register) : Register → Register → Type 1 where
  | done {X : Register} : Path T X X
  | pre {X Z Y : Register} (U : Matrix Z X ℂ) (next : Path T Z Y) : Path T X Y
  | data {R Y : Register} (next : Path T (T.tensor R) Y) : Path T (T.tensor R) Y
  | extra {R Y : Register} (next : Path T (T.tensor R) Y) : Path T (T.tensor R) Y
  | loss {R Y : Register} (next : Path T (T.tensor R) Y) : Path T (T.tensor R) Y

variable {T X Y Z R : Register} {I : Type}
namespace Path

def m {X Y : Register} (d : Path T X Y) : ℕ :=
  match d with
  | done => 0
  | pre _ p | data p | extra p => p.m
  | loss p => p.m + 1

def q {X Y : Register} (d : Path T X Y) : ℕ :=
  match d with
  | done => 0
  | pre _ p | loss p | extra p => p.q
  | data p => p.q + 1

def eval {X Y : Register} (d : Path T X Y) (A : Trial T I) :
    Words d.m I → Matrix Y X ℂ :=
  match d with
  | done => fun _ => 1
  | pre U p => fun z => p.eval A z * U
  | @data _ R _ p => fun z => p.eval A z * (A.data ⊗ₖ (1 : CMatrix R))
  | @extra _ R _ p => fun z => p.eval A z * (A.extra ⊗ₖ (1 : CMatrix R))
  | @loss _ R _ p => fun z =>
    p.eval A (fun i => z i.succ) * (A.loss (z (0 : Fin (p.m+1))) ⊗ₖ (1 : CMatrix R))

def operation [Fintype I] (d : Path T X Y) (A : Trial T I) : MatrixMap X Y :=
  MatrixMap.ofKraus (d.eval A)

end Path

namespace Prefix

def masks {X Y : Register} (p : Prefix T X Y) : Register :=
  match p with
  | done => Register.of Unit
  | pre _ d => d.masks
  | call d => Register.of (d.masks ⊕ d.masks ⊕ d.masks)

def path {X Y : Register} (p : Prefix T X Y) : p.masks → Path T X Y :=
  match p with
  | done => fun _ => .done
  | pre U d => fun j => .pre U (d.path j)
  | call d => Sum.elim (fun j => .data (d.path j))
      (Sum.elim (fun j => .extra (d.path j)) (fun j => .loss (d.path j)))

theorem mask_degree (p : Prefix T X Y) (j : p.masks) :
    (p.path j).m + (p.path j).q ≤ p.len := by
  induction p with
  | done => simp [path,Path.m,Path.q,len]
  | pre _ d ih => exact ih j
  | call d ih =>
    rcases j with j | j | j <;>
      simp only [path, Sum.elim_inl, Sum.elim_inr, Path.m,Path.q,len] <;>
      have := ih j <;> omega

end Prefix

variable [Fintype I]

def Trial.erased (A : Trial T I) : MatrixMap T T := MatrixMap.ofKraus A.loss

def Trial.run (A : Trial T I) : MatrixMap T T :=
  Circuit.ad A.data + (Circuit.ad A.extra + A.erased)

end QuantumSwitch.Accuracy.Cut
