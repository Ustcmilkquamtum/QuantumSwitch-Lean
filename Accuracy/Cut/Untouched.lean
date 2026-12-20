import Accuracy.Cut.Read

/-!
# Untouched private registers do not signal from the suffix

Tracing the two returned control outcomes gives the same matrix as
discarding the entire circuit at the cut, entry by entry including the
off-diagonal entries between private letters.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut

variable {T X Y I J : Type} {Z W C : J → Type}
  [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
  [∀ j, Fintype (W j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]

omit [DecidableEq T] [DecidableEq X] [DecidableEq Y] [Fintype I] [DecidableEq I] in
theorem read_pair (F : Returns X Y Z W) (P : Matrix X I ℂ) (D : Matrix Y T ℂ)
    (j : J) (i i' : I) (z z' : Z j) :
    (read F P D j * (read F P D j)ᴴ) (i,z) (i',z') =
    ∑ w, ((F ⟨j,z',w⟩ * P)ᴴ * (D * Dᴴ) * (F ⟨j,z,w⟩ * P)) i' i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (M N : Matrix Y X ℂ) :
      (M * P)ᴴ * (D * Dᴴ) * (N * P) = (Dᴴ * M * P)ᴴ * (Dᴴ * N * P) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem read_cover (F : Returns X Y Z W) (P : Matrix X I ℂ) (D : Axes Y T)
    (j : J) (i i' : I) (z z' : Z j) :
    (read F P D.F j * (read F P D.F j)ᴴ + read F P D.G j * (read F P D.G j)ᴴ)
      (i,z) (i',z') =
    ∑ w, ((F ⟨j,z',w⟩ * P)ᴴ * (F ⟨j,z,w⟩ * P)) i' i := by
  rw [Matrix.add_apply, read_pair, read_pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.add_apply, ← Matrix.add_mul, ← Matrix.mul_add, D.cover, Matrix.mul_one]

def hidden_general {B A : Type} [Fintype A] (G : B → Matrix A I ℂ) : CMatrix (I × B) :=
  Matrix.of fun iz ix => ((G ix.2)ᴴ * G iz.2) ix.1 iz.1

def assemble (K : ∀ j, W j → Matrix Y (C j) ℂ) (G : ∀ j, Z j → Matrix (C j) X ℂ) :
    Returns X Y Z W := fun b => K b.1 b.2.2 * G b.1 b.2.1

omit [DecidableEq X] [Fintype I] [DecidableEq I] in
theorem untouched (K : ∀ j, W j → Matrix Y (C j) ℂ) (G : ∀ j, Z j → Matrix (C j) X ℂ)
    (hk : ∀ j, ∑ w, (K j w)ᴴ * K j w = 1)
    (P : Matrix X I ℂ) (D : Axes Y T) (j : J) :
    let F := assemble K G
    read F P D.F j * (read F P D.F j)ᴴ + read F P D.G j * (read F P D.G j)ᴴ =
      hidden_general (fun z => G j z * P) := by
  ext ⟨i,z⟩ ⟨i',z'⟩
  rw [read_cover]
  have h (M N : Matrix (C j) X ℂ) : ∑ w, (K j w * M * P)ᴴ * (K j w * N * P) =
      (M * P)ᴴ * (N * P) := by
    have hs (w : W j) : (K j w * M * P)ᴴ * (K j w * N * P) =
        (M * P)ᴴ * ((K j w)ᴴ * K j w) * (N * P) := by
      simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    simp_rw [hs]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hk, Matrix.mul_one]
  change ∑ w, ((K j w * G j z' * P)ᴴ * (K j w * G j z * P)) i' i = _
  rw [← Matrix.sum_apply, h]
  exact rfl

end QuantumSwitch.Accuracy.Cut
