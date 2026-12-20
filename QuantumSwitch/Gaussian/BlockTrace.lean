import QuantumSwitch.Gaussian.BlockWick

/-! # The moment expansion with a single free colour function per Wick permutation -/

open Finset Equiv Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R L : Type} [Fintype K] [DecidableEq K] [Fintype R] [Fintype L] [DecidableEq L]
    {p : ℕ} (A : R → Matrix L L ℂ)

def column (x : Draw K R) := pack A (opBlock (array x))

def blockTrace (p : ℕ) (x : Draw K R) := (((column A x)ᴴ * column A x)^p).trace

theorem column_expansion (p : ℕ) (x : Draw K R) :
    blockTrace A p x = ∑ i : Fin p → R, ∑ j, pairWord A i j * blockWord i j x :=
  pack_trace _ _ _

theorem column_integrable (K : Type) [Fintype K] [DecidableEq K] (hp : 0 < p) :
    Integrable (blockTrace A p) (standard ((K × R) × K)) := by
  rw [show blockTrace A p (K := K) = _ from funext (column_expansion A p)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (block_integrable K hp i j).const_mul _

theorem column_mean (K : Type) [Fintype K] [DecidableEq K] [DecidableEq R] (hp : 0 < p) :
    (∫ x, blockTrace A p x ∂standard ((K × R) × K)) =
      ∑ σ : Perm (Fin p), ∑ i : Fin p → R,
        pairWord A i (fun t => i (σ⁻¹ t)) * loopWeight (Fintype.card K) σ := by
  have hi (i j : Fin p → R) := (block_integrable K hp i j).const_mul (pairWord A i j)
  simp_rw [column_expansion A p]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),integral_const_mul,block_mean K hp,
    Finset.mul_sum]
  rw [commute_three]
  simp only [weight_unique,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',mem_univ,ite_true]

end QuantumSwitch.Gaussian
