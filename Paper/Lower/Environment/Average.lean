import Paper.Lower.Environment.Symmetric
import QuantumSwitch.Stinespring.Yoshida.Twirl

/-!
# The normalized symmetric projection as a Haar integral of tensor powers
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young Yoshida
open scoped ComplexOrder

variable {R : Type} [Fintype R] [DecidableEq R] {k : ℕ}

def seed (r : R) (k : ℕ) : CMatrix (Words k R) :=
  Matrix.single (fun _ => r) (fun _ => r) 1

theorem seed_trace (r : R) (g : Equiv.Perm (Fin k)) :
    ((op (permutations R k) g)ᴴ * seed r k).trace = 1 := by
  rw [seed, Matrix.trace_mul_single, Matrix.conjTranspose_apply, perm_entry]
  simp [Function.comp_def]

theorem algebra_ext {M : CMatrix (Words k R)}
    (hm : M ∈ algebra (permutations R k))
    (h : ∀ g, ((op (permutations R k) g)ᴴ * M).trace = 0) : M = 0 := by
  have he (N : CMatrix (Words k R)) (hn : N ∈ algebra (permutations R k)) :
      (Nᴴ * M).trace = 0 := by
    induction hn using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨g,rfl⟩ := hN
      exact h g
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Matrix.conjTranspose_add, Matrix.add_mul,
        Matrix.trace_add, h₁, h₂, add_zero]
    | smul z N _ hN => rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
        hN, smul_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (he M hm)

theorem sym_algebra (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :
    symTest R k ∈ algebra (permutations R k) := by
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    Submodule.subset_span (Set.mem_range_self g))

theorem sym_mean [Nonempty R] (r : R) (k : ℕ) :
    symTest R k = (symRank R k : ℂ) • mean (seed r k) := by
  apply sub_eq_zero.mp
  apply algebra_ext (Submodule.sub_mem _ (sym_algebra R k)
    (Submodule.smul_mem _ _ (mean_in_algebra _)))
  intro g
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, mean_trace, seed_trace]
  change ((wires R k g)ᴴ * symTest R k).trace - (symRank R k : ℂ) • (1 : ℂ) = 0
  rw [wires_unitary R k g, sym_left, sym_trace, smul_eq_mul, mul_one, sub_self]

theorem seed_orbit (r : R) (U : Matrix.unitaryGroup R ℂ) (a b : Words k R) :
    orbit (seed r k) U a b =
      (∏ i, U.val (a i) r) * conj (∏ i, U.val (b i) r) := by
  rw [orbit, seed, Matrix.mul_apply, Finset.sum_eq_single (fun _ => r)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply, Complex.star_def]
    rfl
  · intro w _ hw
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hw,zero_mul]
  · simp

end

end QuantumSwitch.Paper.Lower.Environment
