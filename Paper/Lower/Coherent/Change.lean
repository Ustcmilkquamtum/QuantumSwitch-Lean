import Paper.Lower.Coherent.Gap

/-!
# Resetting the two vacant records and writing their complements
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

open Reverse Pattern

variable {N m n : ℕ} {E K R : Type}

theorem update_overwrite (e : Fin m ↪o Fin N) (x : Fin N → E)
    (w : Words m E) (p : Fin m) (d : E) :
    update (overwrite e.toEmbedding x w) (e p) d =
      overwrite e.toEmbedding x (update w p d) := by
  let v := overwrite e.toEmbedding x w
  have he : v ∘ e.toEmbedding = w := funext fun i => overwrite_in _ _ _ _
  have hu := overwrite_selected e.toEmbedding v p d
  rw [he] at hu
  exact hu.symm.trans (overwrite_last _ _ _ _)

namespace Lists

variable (L : Lists N (m+1) (n+1)) (ι : R ↪ E) (d : E)
    (z : Log N E K) (p : Fin (m+1)) (t : Fin (n+1))

theorem reset_fill (a : Words (m+1) R) (b : Words (n+1) R) :
    pair (L.left p) (L.right t) (L.fill z (ι ∘ a) (ι ∘ b)).1 d d =
      (L.fill z (gap ι d p (a ∘ p.succAbove)) (gap ι d t (b ∘ t.succAbove))).1 := by
  simp only [pair,fill]
  rw [← overwrite_update L.left.toEmbedding (z := L.right t) (fun i => L.sep i t),
    update_overwrite,update_overwrite,gap_update,gap_update]

theorem write_left (x x' : Words m R) (y : Words n R) :
    overwrite (kept L.left p).toEmbedding
      (L.fill z (gap ι d p x) (gap ι d t y)).1 (ι ∘ x') =
      (L.fill z (gap ι d p x') (gap ι d t y)).1 :=
  kept_write ι d p L.left _ x x'

theorem write_right (x : Words m R) (y y' : Words n R) :
    overwrite (kept L.right t).toEmbedding
      (L.fill z (gap ι d p x) (gap ι d t y)).1 (ι ∘ y') =
      (L.fill z (gap ι d p x) (gap ι d t y')).1 := by
  have hd : ∀ i j, L.left i ≠ kept L.right t j := fun i j => L.sep i (t.succAbove j)
  simp only [fill]
  rw [Environment.disjoint_put L.left (kept L.right t) hd,kept_write]

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
