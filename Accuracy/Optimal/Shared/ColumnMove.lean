import Accuracy.Optimal.Shared.ColumnSite

/-!
# A coherent change to one of k possible X-axis targets

Transfers at distinct sites commute, which leaves only the diagonal
site terms in the commutator tested by the column inequality.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
open Lower Moments

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] {n : ℕ}

def changeX (i : T) (v : T → ℂ) : CMatrix T :=
  Matrix.of fun x y => if x = i then star (v y) else 0

theorem changeX_mul (i j : T) {v : T → ℂ} (hv : weight v = 1) :
    changeX i v * (changeX j v)ᴴ = Matrix.single i j 1 := by
  have he := overlap_self v
  rw [hv,Complex.ofReal_one] at he
  ext x y
  by_cases hx : x = i <;> by_cases hy : y = j
  · simpa [changeX,Matrix.mul_apply,hx,hy,overlap,dotProduct] using he
  · simp [changeX,Matrix.mul_apply,hx,hy,Matrix.single_apply]; grind
  · simp [changeX,Matrix.mul_apply,hx,hy,Matrix.single_apply]; grind
  · simp [changeX,Matrix.mul_apply,hx,hy,Matrix.single_apply]; grind

theorem changeX_pull (i j : T) (v : T → ℂ) :
    (changeX j v)ᴴ * changeX i v = if i = j then ray v else 0 := by
  ext x y
  by_cases h : i = j
  · simp [changeX,Matrix.mul_apply,h,ray,vecMulVec_apply]
  · simp [changeX,Matrix.mul_apply,h]

def moveSum (n : ℕ) (v : T → ℂ) (M : CMatrix D) (i : T) : CMatrix (Sectors n T D) :=
  ∑ s, oneSite s (changeX i v) M

theorem moveSum_cap (h : ℕ) (v : T → ℂ) (M : CMatrix D) (i : T) :
    cap T D n (h+1) * moveSum n v M i * cap T D n h =
      moveSum n v M i * cap T D n h := by
  rw [moveSum,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ => oneSite_cap h s _ _

theorem moveSum_commute (n : ℕ) (v : T → ℂ) {M : CMatrix D} (hm : M*M = 0) (i j : T) :
    Commute (moveSum n v M i) (moveSum n v M j) := by
  unfold Commute SemiconjBy moveSum
  rw [Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hs : s = t
  · subst t
    rw [oneSite_mul,oneSite_mul,hm,oneSite,oneSite,site_zero,
      Matrix.kronecker_zero,Matrix.kronecker_zero]
  · exact (oneSite_commute hs _ _ _ _).eq

theorem moveSum_lie (n : ℕ) {v : T → ℂ} (hv : weight v = 1) (M : CMatrix D) (i j : T) :
    moveSum n v M i * (moveSum n v M j)ᴴ - (moveSum n v M j)ᴴ * moveSum n v M i =
      ∑ s : Fin n, (oneSite s (Matrix.single i j (1:ℂ)) (M*Mᴴ) -
        if i = j then oneSite s (ray v) (Mᴴ*M) else 0) := by
  unfold moveSum
  rw [conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum,oneSite_adjoint]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [oneSite_mul,oneSite_mul,changeX_mul i j hv,changeX_pull]
    split
    · rfl
    · simp only [oneSite,site_zero,Matrix.zero_kronecker]
  · exact fun t _ ht => sub_eq_zero.mpr (oneSite_commute (Ne.symm ht) _ _ _ _).eq

end QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
