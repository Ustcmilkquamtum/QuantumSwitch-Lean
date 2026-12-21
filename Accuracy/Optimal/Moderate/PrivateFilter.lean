import Accuracy.Optimal.Moderate.FreshStep

/-!
# A complete private filter

On success the active inverse is divided by two. This choice uses only
the uniform bound two on the inverse supplied by the metric construction.
The active stage remains coherent until the positive estimate needs it.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped MatrixOrder ComplexOrder
variable {k : ℕ}

abbrev Tag := Bit ⊕ Bit
abbrev Flag := Bool × Tag

def embedTag (e : Tag) (x : Pair k) : Private k := e.elim
  (fun i => .inl (i,x)) (fun i => .inr (i,x))

def tagEquiv (k : ℕ) : (Tag × Pair k) ≃ Private k where
  toFun p := embedTag p.1 p.2
  invFun p := p.elim (fun x => (.inl x.1,x.2)) (fun x => (.inr x.1,x.2))
  left_inv p := by rcases p with ⟨(_|_),_⟩ <;> rfl
  right_inv p := by cases p <;> rfl

def inverseActive (D : Geometry k) : CMatrix (Private k) :=
  Matrix.of (fun x => x.elim
    (fun y => Sum.elim (fun z => D.R y z) (fun _ => 0))
    (fun _ _ => 0))

def halfInverse (D : Geometry k) : CMatrix (Private k) :=
  (2 : ℂ)⁻¹ • inverseActive D

theorem inverse_active_bound (D : Geometry k) : Bound 4 (inverseActive D) := by
  intro v
  have h : Bound 4 D.R := (Bound.of_norm _).mono (by nlinarith [D.bound,norm_nonneg D.R])
  let u := fun e => v (.inl e)
  have he : weight (inverseActive D *ᵥ v) = weight (D.R *ᵥ u) := by
    simp [weight,Matrix.mulVec,dotProduct,inverseActive,u,Fintype.sum_sum_type]
  have h1 : weight v = weight u + weight (fun e => v (.inr e)) := Fintype.sum_sum_type _
  rw [he,h1]
  exact (h u).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (weight_nonneg _)) (by norm_num))

theorem half_inverse_bound (D : Geometry k) : Bound 1 (halfInverse D) := by
  intro v
  rw [halfInverse,smul_mulVec,weight_scale,norm_inv]
  norm_num
  linarith only [inverse_active_bound D v]

def filterOp (D : Geometry k) (success : Bool) : CMatrix (Private k) :=
  if success then halfInverse D else CFC.sqrt (1 - (halfInverse D)ᴴ * halfInverse D)

theorem filter_complete (D : Geometry k) :
    ∑ j, (filterOp D j)ᴴ * filterOp D j = 1 := by
  let M := 1 - (halfInverse D)ᴴ * halfInverse D
  have hp : 0 ≤ M := sub_nonneg.mpr (half_inverse_bound D).le_one
  have he : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.isHermitian
  rw [Fintype.sum_bool]
  change (halfInverse D)ᴴ * halfInverse D + (CFC.sqrt M)ᴴ * CFC.sqrt M = 1
  rw [he,CFC.sqrt_mul_sqrt_self _ hp]
  exact add_sub_cancel _ _

def filterBranch (D : Geometry k) (f : Flag) : Matrix (Pair k) (Private k) ℂ :=
  Matrix.of fun x => filterOp D f.1 (embedTag f.2 x)

theorem filter_active (D : Geometry k) (d : Bit) :
    filterBranch D (true,.inl d) = (2 : ℂ)⁻¹ • D.decode d := by
  ext x y
  cases y <;> simp [filterBranch,filterOp,halfInverse,inverseActive,Geometry.decode,embedTag]

theorem filter_branch_complete (D : Geometry k) :
    ∑ f, (filterBranch D f)ᴴ * filterBranch D f = 1 := by
  rw [← filter_complete D,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext x y
  rw [Matrix.sum_apply,Matrix.mul_apply,← (tagEquiv k).sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun _ _ => rfl)


end QuantumSwitch.Accuracy.Optimal.Moderate
