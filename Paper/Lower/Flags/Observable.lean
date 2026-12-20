import Paper.Lower.Flags.Pure
import QuantumSwitch.Haar.Controls
import Accuracy.Lower.Frame.Coercive

/-!
# Off-diagonal observable on the reference, control and output
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open scoped Matrix.Norms.L2Operator
open QuantumSwitch.Haar (order0 order1 StiefelArray)

variable {K R : Type}

def pick (v : K × Fin 2 × K → ℂ) (b : Fin 2) (a : K × K) : ℂ :=
  v (a.1,b,a.2)

def off (M : CMatrix (K × K)) : CMatrix (K × Fin 2 × K) :=
  Matrix.of fun u v =>
    if u.2.1 = 0 ∧ v.2.1 = 1 then M (u.1,u.2.2) (v.1,v.2.2)
    else if u.2.1 = 1 ∧ v.2.1 = 0 then Mᴴ (u.1,u.2.2) (v.1,v.2.2) else 0

theorem off_selfAdjoint (M : CMatrix (K × K)) : (off M)ᴴ = off M := by
  ext ⟨a,i,b⟩ ⟨c,j,d⟩
  fin_cases i <;> fin_cases j <;> simp [off]

variable [Fintype K]

theorem pick_zero (M : CMatrix (K × K)) (v : K × Fin 2 × K → ℂ) :
    pick (off M *ᵥ v) 0 = M *ᵥ pick v 1 := by
  funext ⟨a,b⟩
  simp [pick,off,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

theorem pick_one (M : CMatrix (K × K)) (v : K × Fin 2 × K → ℂ) :
    pick (off M *ᵥ v) 1 = Mᴴ *ᵥ pick v 0 := by
  funext ⟨a,b⟩
  simp [pick,off,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

theorem weight_pick (v : K × Fin 2 × K → ℂ) :
    weight v = weight (pick v 0) + weight (pick v 1) := by
  simp [weight,pick,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]

theorem overlap_pick (v w : K × Fin 2 × K → ℂ) :
    overlap v w = overlap (pick v 0) (pick w 0) + overlap (pick v 1) (pick w 1) := by
  simp [overlap,pick,Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib]

theorem off_norm [DecidableEq K] (M : CMatrix (K × K)) : ‖off M‖ ≤ ‖M‖ := by
  apply Bound.norm_le _ (norm_nonneg _)
  intro v
  rw [weight_pick, pick_zero, pick_one, weight_pick v, add_comm (weight (pick v 0)), mul_add]
  exact add_le_add ((Bound.of_norm M) _) (((Bound.of_norm M).adjoint (sq_nonneg _)) _)

theorem trace_state (M : CMatrix K) (v : K → ℂ) :
    (rankOneMatrix v * M).trace = overlap v (M *ᵥ v) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,rankOneMatrix_apply,Complex.star_def,
    overlap,Matrix.mulVec,dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [Fintype R] (W V : StiefelArray K R)

def observable : CMatrix (K × Fin 2 × K) := off (order0 W V * (order1 W V)ᴴ)

theorem observable_selfAdjoint : (observable W V)ᴴ = observable W V :=
  off_selfAdjoint _

theorem observable_norm [DecidableEq K] [DecidableEq R] :
    ‖observable W V‖ ≤ (‖order0 W V‖^2 + ‖order1 W V‖^2) / 2 := by
  refine (off_norm _).trans (le_trans (b := ‖order0 W V‖ * ‖order1 W V‖) ?_ ?_)
  · apply Bound.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow]
    exact ((Bound.of_norm _).adjoint (sq_nonneg _)).comp (Bound.of_norm _) (sq_nonneg _)
  · nlinarith only [sq_nonneg (‖order0 W V‖ - ‖order1 W V‖)]

theorem observable_pure (v : K × Fin 2 × K → ℂ) :
    ((rankOneMatrix v * observable W V).trace).re =
      2 * (overlap ((order1 W V)ᴴ *ᵥ pick v 1) ((order0 W V)ᴴ *ᵥ pick v 0)).re := by
  rw [trace_state,observable,overlap_pick,pick_zero,pick_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    adjoint_pair (order0 W V),adjoint_pair (order1 W V),overlap_flip,
    Complex.add_re,Complex.conj_re,two_mul]

end

end QuantumSwitch.Paper.Lower.Flags
