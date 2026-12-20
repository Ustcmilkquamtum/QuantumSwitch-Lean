import QuantumSwitch.Haar.Dual.Embedding

/-!
# The resolvent coefficient for the stabilizer of the distinguished leg

The original alphabet has d+1 letters. The extra formal letter is only
used to read off one block of a permutation operator.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {n d : ℕ} {μ : YoungDiagram}

def coefficient (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :=
  fresh (leg (inverse (Option T) n (Fintype.card T)))

theorem fixed_scalar (hT : Fintype.card T = d+1) (hn : n < Fintype.card T) (hμ : μ.card = n) :
    coefficient T n * schur T n μ = ((factor d μ : ℂ)⁻¹) • schur T n μ := by
  have hh : μ.colLen 0 ≤ d := by have := colLen_le μ 0; omega
  have ha : μ.colLen 0 ≤ Fintype.card T := by omega
  have hb : μ.colLen 0 ≤ Fintype.card (Option T) := by rw [Fintype.card_option]; omega
  rw [coefficient, fresh_close, full_leg, restrict_inverse hn, Matrix.sub_mul,
    restrict_right, close_inverse hμ hh hb, close_inverse hμ hh ha]
  have hre (z : ℂ) (M : CMatrix (Words n (Option T))) :
      restrict (z • M) = z • restrict M := rfl
  rw [hre, restrict_schur, ← sub_smul, ← sum_sub_distrib, Fintype.card_option, hT]
  congr 1
  rw [← Complex.ofReal_inv, ← fixed_coefficient hh, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

omit [Nonempty T] [DecidableEq T] in
/-- Bound before specializing to the input alphabet. -/
theorem fixed_le (hT : Fintype.card T = d+1)
    {k : ℕ} (hk : k < Fintype.card T) (hh : μ.colLen 0 ≤ k) :
    (factor d μ)⁻¹ ≤ ((Fintype.card T : ℝ) - k)⁻¹ := by
  have hpos : (k : ℝ) < Fintype.card T := by exact_mod_cast hk
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (sub_pos.mpr hpos)
  rw [hT]
  push_cast
  exact factor_ge hh (by omega)

end QuantumSwitch.Haar.Dual
