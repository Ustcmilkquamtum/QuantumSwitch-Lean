import Paper.Lower.Coherent.Lists

/-!
# Embedding occupied words into lists with one vacancy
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

variable {N m n : ℕ} {E K R : Type} (ι : R ↪ E) (d : E) (p : Fin (m+1))

def gap : Words m R ↪ Words (m+1) E where
  toFun x := Fin.insertNth p d (ι ∘ x)
  inj' := by
    intro x y h
    funext i
    apply ι.injective
    simpa using congrFun h (p.succAbove i)

@[simp] theorem gap_at (x : Words m R) : gap ι d p x p = d :=
  Fin.insertNth_apply_same p (α := fun _ => E) d (ι ∘ x)

@[simp] theorem gap_kept (x : Words m R) (i : Fin m) :
    gap ι d p x (p.succAbove i) = ι (x i) :=
  Fin.insertNth_apply_succAbove p (α := fun _ => E) d (ι ∘ x) i

theorem gap_of (a : Words (m+1) E) (hp : a p = d)
    (ha : ∀ i, i ≠ p → ∃ x, a i = ι x) : ∃ x, a = gap ι d p x := by
  choose x hx using fun j => ha (p.succAbove j) (p.succAbove_ne j)
  refine ⟨x,?_⟩
  funext i
  rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
  · rw [hp,gap_at]
  · rw [gap_kept,hx]

theorem gap_update (x : Words (m+1) R) :
    update (ι ∘ x) p d = gap ι d p (x ∘ p.succAbove) := by
  funext i
  rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
  · rw [update_self,gap_at]
  · rw [update_of_ne (p.succAbove_ne _),gap_kept]; rfl

def kept (e : Fin (m+1) ↪o Fin N) (p : Fin (m+1)) : Fin m ↪o Fin N :=
  (Fin.succAboveOrderEmb p).trans e

theorem kept_ne (e : Fin (m+1) ↪o Fin N) (i : Fin m) :
    kept e p i ≠ e p := e.injective.ne (p.succAbove_ne i)

theorem kept_write (e : Fin (m+1) ↪o Fin N)
    (z : Fin N → E) (x y : Words m R) :
    overwrite (kept e p).toEmbedding (overwrite e.toEmbedding z (gap ι d p x)) (ι ∘ y) =
      overwrite e.toEmbedding z (gap ι d p y) := by
  funext u
  by_cases hu : ∃ i, e.toEmbedding i = u
  · obtain ⟨i,rfl⟩ := hu
    rcases p.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
    · rw [overwrite_out (kept e i).toEmbedding (s := e.toEmbedding i) (kept_ne i e), overwrite_in, overwrite_in,gap_at,gap_at]
    · rw [overwrite_in,gap_kept]
      exact overwrite_in (kept e p).toEmbedding _ (ι ∘ y) j
  · have he := not_exists.mp hu
    have hf : ∀ j, (kept e p).toEmbedding j ≠ u := fun j => he (p.succAbove j)
    rw [overwrite_out _ hf,overwrite_out _ he,overwrite_out _ he]

end

end QuantumSwitch.Paper.Lower.Coherent
