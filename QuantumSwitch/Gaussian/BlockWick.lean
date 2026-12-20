import QuantumSwitch.Gaussian.BlockWords

/-! # Wick expectation of a prescribed sequence of Gaussian blocks -/

open Finset Equiv Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] {p : ℕ}

def blockWord (i j : Fin p → R) (x : Draw K R) := pairWord (opBlock (array x)) i j

omit [Fintype R] in
theorem block_expansion (hp : 0 < p) (i j : Fin p → R) (x : Draw K R) :
    blockWord i j x = ∑ b : Fin p → K, ∑ a : Fin p → K,
      ∏ t, conj (x ((a t,i t),b t)) * x ((a t,j t),b (finRotate p t)) :=
  adjoint_word hp (fun t => opBlock (array x) (i t)) (fun t => opBlock (array x) (j t))

theorem block_integrable (K : Type) [Fintype K] [DecidableEq K] (hp : 0 < p) (i j : Fin p → R) :
    Integrable (blockWord (K := K) i j) (standard ((K × R) × K)) := by
  rw [show blockWord (K := K) i j = _ from funext (block_expansion hp i j)]
  exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    word_integrable' (fun t => ((a t,i t),b t)) (fun t => ((a t,j t),b (finRotate p t)))

theorem commute_three {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : A → B → C → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (A × B))) (t := (univ : Finset C))
      (f := fun x c => f x.1 x.2 c))

theorem block_mean (K : Type) [Fintype K] [DecidableEq K] [DecidableEq R]
    (hp : 0 < p) (i j : Fin p → R) :
    (∫ x, blockWord i j x ∂standard ((K × R) × K)) =
      ∑ σ, loopWeight (Fintype.card K) σ * matchWeight i j σ := by
  have hi (b a : Fin p → K) :=
    word_integrable' (fun t => ((a t,i t),b t)) (fun t => ((a t,j t),b (finRotate p t)))
  simp_rw [block_expansion hp]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hi b a))]
  simp_rw [integral_finsetSum _ (fun a _ => hi _ a),wick_term,weight_pair,weight_shift]
  rw [commute_three]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [← sum_mul,colors,← mul_sum,colors,loopWeight]
  ring

end QuantumSwitch.Gaussian
