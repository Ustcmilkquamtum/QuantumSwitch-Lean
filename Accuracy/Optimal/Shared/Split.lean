import QuantumSwitch.Channels.Words
import Mathlib.Data.Finset.Sort

/-!
# Extracting a sublist and its complement in chronological order

Both coordinate maps are increasing and cover the indicated finite sets.
The equivalence also factors any tensor of rectangular maps.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

open Matrix
open scoped Kronecker

variable {n : ℕ} {A B : Type}

theorem outside_card (s : Finset (Fin n)) : sᶜ.card = n - s.card := by
  rw [Finset.card_compl,Fintype.card_fin]

def inside (s : Finset (Fin n)) : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl

def outside (s : Finset (Fin n)) : Fin (n - s.card) ↪o Fin n :=
  sᶜ.orderEmbOfFin (outside_card s)

@[simp] theorem inside_mem (s : Finset (Fin n)) (i : Fin s.card) : inside s i ∈ s :=
  s.orderEmbOfFin_mem rfl i

@[simp] theorem outside_notMem (s : Finset (Fin n)) (i : Fin (n - s.card)) :
    outside s i ∉ s := Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem (outside_card s) i)

theorem exists_inside {s : Finset (Fin n)} {i : Fin n} (h : i ∈ s) :
    ∃ j, inside s j = i := by
  change i ∈ Set.range (s.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact h

theorem exists_outside {s : Finset (Fin n)} {i : Fin n} (h : i ∉ s) :
    ∃ j, outside s j = i := by
  change i ∈ Set.range (sᶜ.orderEmbOfFin (outside_card s))
  rw [Finset.range_orderEmbOfFin]
  exact Finset.mem_compl.mpr h

def join (s : Finset (Fin n)) (w : Words s.card A × Words (n - s.card) A) : Words n A :=
  fun i => if h : i ∈ s then w.1 (exists_inside h).choose
    else w.2 (exists_outside h).choose

@[simp] theorem join_inside (s : Finset (Fin n)) (w : Words s.card A × Words (n-s.card) A)
    (i : Fin s.card) : join s w (inside s i) = w.1 i := by
  rw [join,dite_eq_left (inside_mem s i)]
  exact congrArg w.1 ((inside s).injective (exists_inside (inside_mem s i)).choose_spec)

@[simp] theorem join_outside (s : Finset (Fin n)) (w : Words s.card A × Words (n-s.card) A)
    (i : Fin (n - s.card)) : join s w (outside s i) = w.2 i := by
  rw [join,dite_eq_right (outside_notMem s i)]
  exact congrArg w.2 ((outside s).injective (exists_outside (outside_notMem s i)).choose_spec)

def split (A : Type) (s : Finset (Fin n)) :
    Words n A ≃ Words s.card A × Words (n-s.card) A where
  toFun w := (w ∘ inside s, w ∘ outside s)
  invFun := join s
  left_inv w := by
    funext i
    by_cases hi : i ∈ s
    · obtain ⟨j,rfl⟩ := exists_inside hi
      rw [join_inside]
      rfl
    · obtain ⟨j,rfl⟩ := exists_outside hi
      rw [join_outside]
      rfl
  right_inv w := Prod.ext (funext (join_inside s w)) (funext (join_outside s w))

@[simp] theorem split_fst (s : Finset (Fin n)) (w : Words n A) (i : Fin s.card) :
    (split A s w).1 i = w (inside s i) := rfl

@[simp] theorem split_snd (s : Finset (Fin n)) (w : Words n A) (i : Fin (n-s.card)) :
    (split A s w).2 i = w (outside s i) := rfl

@[simp] theorem split_symm_inside (s : Finset (Fin n))
    (w : Words s.card A × Words (n-s.card) A) (i : Fin s.card) :
    (split A s).symm w (inside s i) = w.1 i := join_inside s w i

@[simp] theorem split_symm_outside (s : Finset (Fin n))
    (w : Words s.card A × Words (n-s.card) A) (i : Fin (n-s.card)) :
    (split A s).symm w (outside s i) = w.2 i := join_outside s w i

@[to_additive]
theorem prod_inside {M : Type} [CommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ∏ i, f (inside s i) = ∏ i ∈ s, f i := by
  exact Finset.prod_bij (fun i _ => inside s i) (fun i _ => inside_mem s i)
    (fun _ _ _ _ h => (inside s).injective h) (fun i hi =>
      (exists_inside hi).elim fun j hj => ⟨j,Finset.mem_univ _,hj⟩) (fun _ _ => rfl)

@[to_additive]
theorem prod_outside {M : Type} [CommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ∏ i, f (outside s i) = ∏ i ∈ sᶜ, f i := by
  exact Finset.prod_bij (fun i _ => outside s i)
    (fun i _ => Finset.mem_compl.mpr (outside_notMem s i))
    (fun _ _ _ _ h => (outside s).injective h) (fun i hi =>
      (exists_outside (Finset.mem_compl.mp hi)).elim fun j hj =>
        ⟨j,Finset.mem_univ _,hj⟩) (fun _ _ => rfl)

theorem split_tensor (s : Finset (Fin n)) (F : Fin n → Matrix B A ℂ) :
    (Words.tensor F).submatrix (split B s).symm (split A s).symm =
      Words.tensor (F ∘ inside s) ⊗ₖ Words.tensor (F ∘ outside s) := by
  ext u v
  rw [submatrix_apply, Words.tensor_entry,← Finset.prod_mul_prod_compl s,
    ← prod_inside,← prod_outside]
  simp

end QuantumSwitch.Accuracy.Optimal.Shared
