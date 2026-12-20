import Paper.Lower.Coherent.Capture
import Paper.Lower.Coherent.Change

/-!
# Discarded mass measured directly on the two lists of surviving records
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

variable {N m n : ℕ} {E K R : Type} [Fintype E] [DecidableEq E] [Fintype R]
  [DecidableEq R] (ι : R ↪ E) (d : E)

def filterLog (e : Fin m ↪o Fin N) (k : ℕ) : Module.End ℂ (Log N E K → ℂ) :=
  (ports e.toEmbedding).act
    (Environment.inflate (Environment.words ι m) (Environment.window R m k))

theorem filter_entry (e : Fin m ↪o Fin N) (k : ℕ)
    (v : Log N E K → ℂ) (z : Log N E K) (a : Words m R) (ha : z.1 ∘ e = ι ∘ a) :
    filterLog ι e k v z =
      ∑ b, Environment.window R m k a b * v (overwrite e.toEmbedding z.1 (ι ∘ b),z.2) := by
  change (Environment.inflate (Environment.words ι m) (Environment.window R m k) *ᵥ
    (v ∘ (ports e.toEmbedding).put z)) (z.1 ∘ e) = _
  rw [show z.1 ∘ e = Environment.words ι m a from ha,Environment.inflate_row]
  rfl

theorem weight_restrict {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Injective f) (u : Y → ℂ) :
    weight (u ∘ f) ≤ weight u := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image f))
    (f := fun y => ‖u y‖^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hf.injOn] at h
  exact h

namespace Lists

variable (L : Lists N (m+1) (n+1)) (h : PairFamily N E K)
    (p : Fin (m+1)) (t : Fin (n+1)) (k : ℕ)

def trim : Log N E K → ℂ :=
  filterLog ι (kept L.left p) k
    (filterLog ι (kept L.right t) k (h (L.left p) (L.right t)))

theorem capture_trim :
    cutSlices (L.captured ι d h) k p t = L.trim ι h p t k ∘ L.image ι d p t := by
  funext ⟨s,x,y⟩
  let o (a : Words m R) (b : Words n R) := L.fill s.val (gap ι d p a) (gap ι d t b)
  have ha : (o x y).1 ∘ kept L.left p = ι ∘ x := by
    funext j
    exact (congrFun (L.fill_left s.val (gap ι d p x) (gap ι d t y)) (p.succAbove j)).trans
      (gap_kept ι d p x j)
  have hb (a : Words m R) : (o a y).1 ∘ kept L.right t = ι ∘ y := by
    funext j
    exact (congrFun (L.fill_right s.val (gap ι d p a) (gap ι d t y)) (t.succAbove j)).trans
      (gap_kept ι d t y j)
  change _ = L.trim ι h p t k (o x y)
  rw [trim,filter_entry ι _ _ _ _ x ha,cutSlices]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show overwrite (kept L.left p).toEmbedding (o x y).1 (ι ∘ a) = (o a y).1 from
      L.write_left ι d s.val p t x a y,
    show ((o a y).1,(o x y).2) = o a y from rfl,
    filter_entry ι _ _ _ _ y (hb a),Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show overwrite (kept L.right t).toEmbedding (o a y).1 (ι ∘ b) = (o a b).1 from
      L.write_right ι d s.val p t a y b, mul_assoc]
  rfl

variable [Fintype K]

theorem loss_le :
    weight (L.captured ι d h p t - cutSlices (L.captured ι d h) k p t) ≤
      weight (h (L.left p) (L.right t) - L.trim ι h p t k) := by
  rw [L.capture_trim]
  have he : L.captured ι d h p t - L.trim ι h p t k ∘ L.image ι d p t =
      (h (L.left p) (L.right t) - L.trim ι h p t k) ∘ L.image ι d p t := rfl
  rw [he]
  exact weight_restrict (L.image ι d p t) (L.image_injective ι d p t)
    (h (L.left p) (L.right t) - L.trim ι h p t k)

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
