import Accuracy.Optimal.Shared.RowRule
import Accuracy.Optimal.Shared.CollectiveFirst

/-!
# Finite quadrature for the first marked collective moment

The marked entries have bidegree (n+1,n+1). A sphere rule for n+1
copies of the pair space therefore integrates all of them exactly.
The radial factor is common to every entry.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def radialWeight (T : Type) [Fintype T] (n : ℕ) : ℝ :=
  n.factorial * symDimension (Fintype.card T) n

theorem radialWeight_nonneg (T : Type) [Fintype T] (n : ℕ) : 0 ≤ radialWeight T n := by
  unfold radialWeight symDimension
  positivity

omit [Fintype T] in
theorem masked_word (u v : Words n T) (x : T → ℂ) :
    masked Finset.univ (ray x) v u = wordMonomial u v x := by
  simp [masked,Words.tensor_entry,ray,vecMulVec_apply,wordMonomial,mul_comm]

theorem RowRule.word_quadrature (F : RowRule T n) (u v : Words n T) :
    ∑ j, (radialWeight T n * F.weight j) • wordMonomial u v (F.sample j) =
      ∫ x, wordMonomial u v x ∂standard T := by
  simp_rw [← masked_word]
  have he := congrArg (fun M => M v u)
    (masked_ray_gaussian (T:=T) (Finset.univ : Finset (Fin n)))
  rw [meanMat_apply,← F.complete le_rfl,Finset.card_univ,Fintype.card_fin,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.sum_apply] at he
  rw [he]
  simp only [radialWeight,Matrix.smul_apply,← smul_smul,← Finset.smul_sum]
  simp [Complex.real_smul]

theorem RowRule.marked_quadrature (F : RowRule (T × T) (n+1)) (i j : T)
    (u v : Words n T) :
    ∑ r, (radialWeight (T × T) (n+1) * F.weight r) • markedEntry i j u v (F.sample r) =
      ∫ x, markedEntry i j u v x ∂standard (T × T) := by
  have hi (a : Words n T) (b : T) : Integrable (wordMonomial
      (Fin.cons (b,j) (pairWord a u)) (Fin.cons (b,i) (pairWord a v))) (standard (T × T)) :=
    word_integrable' _ _
  simp_rw [markedEntry_expand,Finset.smul_sum]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b,Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => F.word_quadrature _ _

theorem RowRule.raw_quadrature (F : RowRule (T × T) (n+1)) (i j : T) :
    ∑ r, (radialWeight (T × T) (n+1) * F.weight r) •
      (collectiveK (F.sample r) j i • wordPower n (collectiveK (F.sample r))) =
      meanMat (standard (T × T)) (fun x => collectiveK x j i • wordPower n (collectiveK x)) := by
  ext u v
  rw [Matrix.sum_apply,meanMat_apply]
  simp only [Matrix.smul_apply]
  exact F.marked_quadrature i j u v

theorem RowRule.first_quadrature (F : RowRule (T × T) (n+1)) (i j : T) :
    ∑ r, (radialWeight (T × T) (n+1) * F.weight r) •
      (collectiveK (F.sample r) j i • collectiveEffect n (F.sample r)) =
      ((Fintype.card T : ℂ) * delta j i) • (1 : CMatrix (Words n T)) +
        collectiveOp n (Matrix.single i j 1) := by
  rw [← collectiveFirst]
  simp_rw [collectiveMarked]
  rw [meanMat_right ((rawMarked_int i j n).left _),meanMat_left (rawMarked_int i j n),
    ← F.raw_quadrature,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by simp only [Matrix.mul_smul,Matrix.smul_mul]

end QuantumSwitch.Accuracy.Optimal.Shared
