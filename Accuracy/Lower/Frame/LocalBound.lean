import Accuracy.Lower.Frame.Comparison
import Accuracy.Lower.Frame.Spectator
import Accuracy.Lower.Frame.MatrixBounds

/-!
# From local vector estimates to tests on a full circuit

A rule outside the query need only act on a spectator and the
emitted record. The local Hilbert-space estimate is tested on
arbitrary spectator-target vectors. The unchanged suffix and all
earlier histories are then handled by the paired Gram comparison.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix Function
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {T X Y : Register} {n : ℕ} {E R S U : Type}
  [Fintype E] [Fintype R] [Fintype S] [Fintype U]
  [DecidableEq R] [DecidableEq S] [DecidableEq U]
  {c : Comb T X Y n} {s : Fin n} {b : Base T E n}

def localOp (F : Rule T E R S) : Matrix ((S × E) × T) (R × T) ℂ :=
  Matrix.of fun p q => F p.1.1 q.1 p.1.2 p.2 q.2

omit [Fintype R] [DecidableEq R] [DecidableEq S] in
theorem effect_eq (F : Rule T E R S) : effect F = (localOp F)ᴴ * localOp F := by
  ext ⟨r,i⟩ ⟨u,j⟩
  simp [effect, innerStep, localOp, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

omit [DecidableEq R] [DecidableEq S] [DecidableEq U] in
theorem effect_le {F : Rule T E R S} {G : Rule T E R U} {a : ℝ}
    (h : ∀ v, weight (localOp F *ᵥ v) ≤ a * weight (localOp G *ᵥ v)) :
    effect F ≤ (a : ℂ) • effect G := by
  rw [effect_eq, effect_eq, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    simp
  · intro v
    change (0 : ℂ) ≤ overlap v ((((a : ℂ) • ((localOp G)ᴴ * localOp G)) -
      (localOp F)ᴴ * localOp F) *ᵥ v)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, overlap_sub_right, overlap_smul_right,
      adjoint_pair (localOp G)ᴴ, adjoint_pair (localOp F)ᴴ,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, overlap_self,
      overlap_self]
    exact sub_nonneg.mpr (by exact_mod_cast h v)

def afterRule (M : Matrix (S × E) (R × E) ℂ) (A : E → CMatrix T) : Rule T E R S :=
  fun u r => changeRecord (corner M u r) A

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S] in
theorem after_entry (M : Matrix (S × E) (R × E) ℂ) (A : E → CMatrix T)
    (u : S) (e : E) (y : T) (r : R) (x : T) :
    localOp (afterRule M A) ((u,e),y) (r,x) =
      ∑ i, M (u,e) (r,i) * A i y x := by
  simp only [localOp, afterRule, corner, Matrix.of_apply, changeRecord, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem touch_pair (M : Matrix (S × E) (R × E) ℂ) (N : Matrix (U × E) (R × E) ℂ)
    {v : Space c E R → ℂ} (hv : v ∈ sector c R (b.before s.val)) :
    (touch c s M v,touch c s N v) ∈
      paired c b s (afterRule M (b.family s)) (afterRule N (b.family s)) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨A,hA,r,x,rfl⟩
    rw [touch_atom, touch_atom, hA s le_rfl]
    exact pair_insert hA r x _ _
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add _ _ _ _ hi hj =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hi hj
  | smul z _ _ hi =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ z hi

theorem fresh_bound_at [Nonempty E] (M : Matrix (S × E) (R × E) ℂ)
    (N : Matrix (U × E) (R × E) ℂ)
    {v : Space c E R → ℂ} (hv : v ∈ sector c R (b.before s.val)) {a : ℝ}
    (h : ∀ w, weight (localOp (afterRule M (b.family s)) *ᵥ w) ≤
      a * weight (localOp (afterRule N (b.family s)) *ᵥ w)) :
    weight (touch c s M v) ≤ a * weight (touch c s N v) :=
  local_bound (touch_pair M N hv) (effect_le h)

end QuantumSwitch.Accuracy.Lower.Frame
