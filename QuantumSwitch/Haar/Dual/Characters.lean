import QuantumSwitch.Haar.Dual.PieriCharacter

/-!
# Dual Pieri identity of normalized characters

An ordinary or mixed character is the trace on the full tensor-power
sector divided by the dimension of the corresponding Specht module.
This removes exactly the commuting permutation action.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open scoped Classical
variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ} {μ ν : YoungDiagram}

def char (n : ℕ) (μ : YoungDiagram) : Func T :=
  fun U => (specht μ : ℂ)⁻¹ * (schur T n μ * rep n U).trace

def charMinus (n : ℕ) (ν : YoungDiagram) : Func T :=
  fun U => (specht ν : ℂ)⁻¹ * (negative T n ν * rho n U).trace

def charBranch (n : ℕ) (μ ν : YoungDiagram) : Func T :=
  fun U => (specht ν : ℂ)⁻¹ * (positive T n μ ν * rho (n+1) U).trace

theorem char_coeff (n : ℕ) (μ : YoungDiagram) :
    char (T := T) n μ = fun U => (specht μ : ℂ)⁻¹ * coeff (rep n) (schur T n μ) U := by
  funext U
  simp only [char, coeff, schur_adjoint]

theorem charMinus_coeff (n : ℕ) (ν : YoungDiagram) :
    charMinus (T := T) n ν =
      fun U => (specht ν : ℂ)⁻¹ * coeff (rho n) (negative T n ν) U := by
  funext U
  simp only [charMinus, coeff, negative_star]

theorem parent_trace (ν : YoungDiagram) (U : Frame T) :
    (amp T (schur T n ν) * rho n U).trace =
      conj U.val.trace * (schur T n ν * rep n U).trace := by
  change (((1 : CMatrix T) ⊗ₖ schur T n ν) * ((U.valᴴ)ᵀ ⊗ₖ rep n U)).trace = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_transpose,
    Matrix.trace_conjTranspose, Complex.star_def]

theorem pieri_vacuum (ν : YoungDiagram) (U : Frame T) :
    conj U.val.trace * char 0 ν U = charMinus 0 ν U := by
  rw [char, charMinus, negative_vacuum, parent_trace, mul_left_comm]

variable [Nonempty T]

theorem char_one (hμ : μ.card = n) :
    char n μ (1 : Frame T) = (weyl (Fintype.card T) μ : ℂ) := by
  have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
  rw [char, rep_one, Matrix.mul_one, schur_trace hμ]
  field_simp

theorem charMinus_one (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (hν : ν.card = n) :
    charMinus n ν (1 : Frame T) =
      (alternant (fun i => node ν i + if i = d then -1 else 0) (d+1) : ℂ) := by
  have hf : (specht ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos ν).ne'
  have hh : ν.colLen 0 ≤ d := by have := colLen_le ν 0; omega
  rw [charMinus, rho_one, Matrix.mul_one, negative, dual_dimension hT hn hν,
    factor_dimension hh, ← weyl_cast, Complex.ofReal_mul, Complex.ofReal_natCast, hT]
  field_simp

theorem charBranch_eq (hn : n < Fintype.card T) (hμ : μ.card = n) (hb : Branch μ ν) :
    charBranch (T := T) n μ ν = char n μ := by
  have hf : (specht ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos ν).ne'
  funext U
  rw [charBranch, positive_trace hn hμ hb, char, div_eq_mul_inv, ← mul_assoc,
    ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

/-- Each removal occurs once after dividing away the permutation multiplicity. -/
theorem pieri_character (hn : n < Fintype.card T) (ν : YoungDiagram) (U : Frame T) :
    conj U.val.trace * char (n+1) ν U = charMinus (n+1) ν U +
      ∑ μ ∈ (shapes n).filter (fun μ => Branch μ ν), char n μ U := by
  rw [char, mul_left_comm, ← parent_trace, ← pieri_filter hn ν, Matrix.add_mul,
    Matrix.sum_mul, Matrix.trace_add, Matrix.trace_sum, mul_add, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun μ hμ => ?_
  exact congrFun (charBranch_eq hn (mem_shapes.mp (mem_filter.mp hμ).1)
    (mem_filter.mp hμ).2) U

end QuantumSwitch.Haar.Dual
