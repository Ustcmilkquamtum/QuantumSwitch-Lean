import QuantumSwitch.Haar.Dual.Characters

/-!
# Character orthogonality with the permutation multiplicities removed

For a fixed tensor degree below the ambient dimension, the negative
characters have unit norm, are pairwise orthogonal, and are orthogonal
to every ordinary character of the lowered degree.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ} {μ ν : YoungDiagram}

theorem char_continuous (n : ℕ) (μ : YoungDiagram) :
    Continuous (char (T := T) n μ) := by
  rw [char_coeff]
  exact continuous_const.mul (coeff_continuous rep_continuous _)

theorem charMinus_continuous (n : ℕ) (μ : YoungDiagram) :
    Continuous (charMinus (T := T) n μ) := by
  rw [charMinus_coeff]
  exact continuous_const.mul (coeff_continuous rho_continuous _)

theorem negative_equivariant (μ : YoungDiagram) : Equivariant (negative T n μ) :=
  fun g => (Q_perm g).mul_left ((schur_perm T n μ g).map (amp T))

theorem negative_Q (μ : YoungDiagram) : negative T n μ * Q T n = negative T n μ := by
  rw [negative, Matrix.mul_assoc, ← (Q_schur μ).eq, ← Matrix.mul_assoc, Q_idem]

theorem Q_negative (μ : YoungDiagram) : Q T n * negative T n μ = negative T n μ := by
  rw [negative, ← Matrix.mul_assoc, Q_idem]

theorem amp_negative (μ : YoungDiagram) :
    amp T (schur T n μ) * negative T n μ = negative T n μ := by
  rw [negative, ← Matrix.mul_assoc, ← (Q_schur μ).eq, Matrix.mul_assoc,
    ← map_mul, schur_square]

variable [Nonempty T]

theorem pairing_normalize (f g : Func T) (i j : ℕ) :
    pairing (fun U => (i : ℂ)⁻¹ * f U) (fun U => (j : ℂ)⁻¹ * g U) =
      (j : ℂ)⁻¹ * ((i : ℂ)⁻¹ * pairing f g) := by
  rw [pairing_mul, ← pairing_swap, pairing_mul, map_mul, map_inv₀, map_natCast, pairing_swap]

theorem char_inner (hμ : μ.card = n) (hd : μ.colLen 0 ≤ Fintype.card T) (ν : YoungDiagram) :
    pairing (char (T := T) n μ) (char n ν) = if μ = ν then 1 else 0 := by
  rw [char_coeff, char_coeff, pairing_normalize, ordinary_pair,
    ordinary _ hμ (schur_perm T n μ) (schur_square _ _ _), schur_adjoint,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  by_cases he : μ = ν
  · subst ν
    have hw : (weyl (Fintype.card T) μ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (weyl_pos hd).ne'
    have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
    rw [ite_eq_left rfl, schur_square, schur_trace hμ, weight, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
  · simp [schur_orthogonal T n (Ne.symm he), he]

theorem charMinus_inner (hn : n < Fintype.card T) (hμ : μ.card = n) (ν : YoungDiagram) :
    pairing (charMinus (T := T) n μ) (charMinus n ν) = if μ = ν then 1 else 0 := by
  obtain ⟨d,hT⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := T))
  rw [charMinus_coeff, charMinus_coeff, pairing_normalize, mixed_pair,
    dual hT hn hμ _ (negative_equivariant μ) (amp_negative μ) (Q_negative μ) (negative_Q μ),
    negative_star, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  by_cases he : μ = ν
  · subst ν
    have hd : μ.colLen 0 ≤ Fintype.card T := (colLen_le μ 0).trans (by omega)
    have hw : (weyl (Fintype.card T) μ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (weyl_pos hd).ne'
    have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
    have hp := Complex.ofReal_ne_zero.mpr (factor_pos d μ).ne'
    rw [ite_eq_left rfl, negative_idem, negative, dual_dimension hT hn hμ, weight,
      Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
  · simp [negative_cross (T := T) (n := n) (Ne.symm he), he]

theorem charMinus_ordinary (n : ℕ) (μ ν : YoungDiagram) :
    pairing (charMinus (T := T) (n+1) ν) (char n μ) = 0 := by
  rw [charMinus_coeff, char_coeff, pairing_normalize, orthogonal _ (Q_negative ν),
    mul_zero, mul_zero]

theorem ordinary_charMinus (n : ℕ) (μ ν : YoungDiagram) :
    pairing (char (T := T) n μ) (charMinus (n+1) ν) = 0 := by
  rw [← pairing_swap, charMinus_ordinary, map_zero]

end QuantumSwitch.Haar.Dual
