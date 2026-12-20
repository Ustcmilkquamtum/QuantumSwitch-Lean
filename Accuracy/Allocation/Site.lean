import Accuracy.Allocation.Transfer
import Accuracy.Allocation.Overlap

/-!
# One-site operators and their blocks

The pair index is kept separate from the word of erasures. Before
normalization each Bell operator has matrix units as its blocks.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I A B : Type} [Fintype I] [DecidableEq I] {m : ℕ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

abbrev Record (I : Type) (m : ℕ) := Pair I × Words m (Letter I)

def atSite (i : Fin m) (M : CMatrix A) := site (1 : CMatrix A) M i

omit [Fintype A] in
@[simp] theorem atSite_one (i : Fin m) : atSite i (1 : CMatrix A) = 1 := by
  rw [atSite,site_self,power_one]

@[simp] theorem atSite_mul (i : Fin m) (M N : CMatrix A) :
    atSite i M * atSite i N = atSite i (M * N) := by
  rw [atSite,atSite,site_mul,Matrix.one_mul]
  rfl

omit [Fintype A] in
@[simp] theorem atSite_star (i : Fin m) (M : CMatrix A) :
    (atSite i M)ᴴ = atSite i Mᴴ := by
  rw [atSite,site_adjoint,Matrix.conjTranspose_one]
  rfl

theorem atSite_comm {i j : Fin m} (h : i ≠ j) (M N : CMatrix A) :
    atSite i M * atSite j N = atSite j N * atSite i M := by
  unfold atSite site
  rw [Words.tensor_mul,Words.tensor_mul]
  congr 1
  funext u
  by_cases hu : u = i
  · simp [hu,h]
  · simp [hu]

omit [Fintype A] in
@[simp] theorem atSite_zero (i : Fin m) : atSite i (0 : CMatrix A) = 0 := by
  ext; simp [atSite,site_entry]

omit [Fintype A] in
theorem atSite_sum {K : Type} [Fintype K] (i : Fin m) (M : K → CMatrix A) :
    ∑ k, atSite i (M k) = atSite i (∑ k, M k) := by
  ext
  simp only [atSite,site_entry,Matrix.sum_apply,Finset.sum_mul]

def cell (a b : A) (X : CMatrix (A × B)) : CMatrix B :=
  X.submatrix (Prod.mk a) (Prod.mk b)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem by_cells {X Y : CMatrix (A × B)} (h : ∀ a b, cell a b X = cell a b Y) : X = Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun M => M i j) (h a b)

omit [DecidableEq A] [DecidableEq B] in
theorem cell_mul (a b : A) (X Y : CMatrix (A × B)) :
    cell a b (X*Y) = ∑ c, cell a c X * cell c b Y := by
  ext
  simp only [cell, Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem cell_star (a b : A) (X : CMatrix (A × B)) :
    cell a b Xᴴ = (cell b a X)ᴴ := rfl

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem cell_smul (a b : A) (X : CMatrix (A × B)) (z : ℂ) :
    cell a b (z • X) = z • cell a b X := rfl

omit [DecidableEq B] in
theorem cell_right (a b : A) (X : CMatrix (A × B)) (M : CMatrix B) :
    cell a b (X * ((1 : CMatrix A) ⊗ₖ M)) = cell a b X * M := by
  ext
  simp [cell,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [DecidableEq B] in
theorem cell_left (a b : A) (X : CMatrix (A × B)) (M : CMatrix B) :
    cell a b (((1 : CMatrix A) ⊗ₖ M) * X) = M * cell a b X := by
  ext
  simp [cell,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

def unnormalized (I : Type) [DecidableEq I] (c d : Color) (i : Fin m) :
    CMatrix (Record I m) :=
  Matrix.of fun p q => atSite i (unit c d p.1 q.1) p.2 q.2

omit [Fintype I] in
theorem cell_raw (c d : Color) (i : Fin m) (a b : Pair I) :
    cell a b (unnormalized I c d i) = atSite i (unit c d a b) := rfl

theorem unit_mul (c d e : Color) (a b x y : Pair I) :
    unit c d a b * unit d e x y = if b = x then unit c e a y else 0 := by
  by_cases h : b = x
  · subst b; simp [unit]
  · rw [ite_eq_right h,unit,unit,Matrix.single_mul_single_of_ne]
    exact fun hh => h (congrArg Prod.snd hh)

omit [Fintype I] in
theorem unit_star (c d : Color) (a b : Pair I) : (unit c d a b)ᴴ = unit d c b a := by
  rw [unit,Matrix.conjTranspose_single,star_one]
  rfl

omit [Fintype I] in
theorem raw_star (I : Type) [DecidableEq I] (c d : Color) (i : Fin m) :
    (unnormalized I c d i)ᴴ = unnormalized I d c i := by
  apply by_cells
  intro a b
  rw [cell_star,cell_raw,cell_raw,atSite_star,unit_star]

theorem raw_mul (I : Type) [Fintype I] [DecidableEq I] (c d e : Color) (i : Fin m) :
    unnormalized I c d i * unnormalized I d e i =
      (Fintype.card (Pair I) : ℂ) • unnormalized I c e i := by
  apply by_cells
  intro a b
  rw [cell_smul]
  simp only [cell_mul,cell_raw,atSite_mul,unit_mul,ite_true,Finset.sum_const,
    Finset.card_univ,Nat.cast_smul_eq_nsmul]

end QuantumSwitch.Accuracy.Allocation
