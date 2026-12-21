import Accuracy.Optimal.Precision.Projection
import Accuracy.Lower.Frame.Measurement
import Mathlib.Analysis.Matrix.Order

/-!
# Completing a finite private instrument

Success labels expose a record with no star component. The failure
register retains the untouched star branch. The completion is applied
to the private space and does not change the simulator's visible channel.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder

section Completion

variable {X I : Type} [Fintype X] [Fintype I]

def stack (D : I → CMatrix X) : Matrix (I × X) X ℂ :=
  Matrix.of fun y x => D y.1 y.2 x

theorem stack_gram (D : I → CMatrix X) :
    (stack D)ᴴ * stack D = ∑ i, (D i)ᴴ * D i := by
  ext x y
  simp only [stack, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Matrix.of_apply]

theorem stack_bound (D : I → CMatrix X) {a : ℝ} (h : ∀ i, Bound a (D i)) :
    Bound (Fintype.card I * a) (stack D) := by
  intro v
  rw [weight_prod]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i v)).trans ?_
  simp [mul_assoc]

variable [DecidableEq X]

def rest (D : I → CMatrix X) : CMatrix X :=
  CFC.sqrt ((1 : CMatrix X) - (stack D)ᴴ * stack D)

def complete (D : I → CMatrix X) : Option I → CMatrix X
  | none => rest D
  | some i => D i

theorem complete_iso {D : I → CMatrix X} (h : Bound 1 (stack D)) :
    ∑ i, (complete D i)ᴴ * complete D i = 1 := by
  rw [Fintype.sum_option, complete]
  simp only [complete, ← stack_gram]
  have hp : 0 ≤ (1 : CMatrix X) - (stack D)ᴴ * stack D := sub_nonneg.mpr h.le_one
  have hh : (rest D)ᴴ = rest D := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  rw [hh,rest,CFC.sqrt_mul_sqrt_self _ hp, sub_add_cancel]

end Completion

section Star

variable {I : Type} [Fintype I]

def branch (D : I → CMatrix (Record k)) (i : Option I) : CMatrix (Raw k) :=
  Matrix.fromBlocks (complete D i) 0 0 (if i = none then 1 else 0)

theorem branch_iso {D : I → CMatrix (Record k)} (h : Bound 1 (stack D)) :
    ∑ i, (branch D i)ᴴ * branch D i = 1 := by
  have he := complete_iso h
  ext (x|x) (y|y)
  · have hx := congrArg (fun W => W x y) he
    simpa [branch, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      using hx
  · simp [branch, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [branch, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  · rw [Fintype.sum_option]
    simp [branch, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]

theorem branch_some (D : I → CMatrix (Record k)) (i : I) (v : Raw k → ℂ) :
    branch D (some i) *ᵥ v = left (D i *ᵥ fun x => v (.inl x)) := by
  funext y
  cases y <;> simp [branch, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, left, complete]

/-- The effect on a released record keeps the star component zero. -/
theorem branch_pull (D : I → CMatrix (Record k)) (i : I) (M : CMatrix (Record k)) :
    (branch D (some i))ᴴ * Matrix.fromBlocks M 0 0 (0 : CMatrix Unit) * branch D (some i) =
      Matrix.fromBlocks ((D i)ᴴ * M * D i) 0 0 0 := by
  simp [branch, complete, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

end Star

theorem groups_vec (D : Bit → CMatrix (Pair k)) (u : Record k → ℂ)
    (c : Bit) (r : Pair k) :
    (groups D *ᵥ u) (c,r) = (D c *ᵥ fun p => u (c,p)) r := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, groups, ite_mul]

theorem groups_bound {D : Bit → CMatrix (Pair k)} {a : ℝ} (h : ∀ c, Bound a (D c)) :
    Bound a (groups D) := by
  intro v
  rw [weight_prod, weight_prod v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  simp only [groups_vec]
  exact h c _

theorem testA_bound (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (a : Tag K) (δ : ℂ) {B : ℝ} (h : ∀ t, Bound B (C t)) (hB : 0 ≤ B) :
    Bound (‖δ‖^2 * (B * 4)) (testA G C a δ) := by
  have hR : Bound 4 G.R := (Bound.of_norm _).mono (by nlinarith [G.bound,norm_nonneg G.R])
  exact (hR.comp (groups_bound (fun c => h (angle a c))) hB).scalar _

end QuantumSwitch.Accuracy.Optimal.Precision
