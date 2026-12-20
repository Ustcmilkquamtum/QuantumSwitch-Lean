import QuantumSwitch.Haar.Dual.PieriSum

/-!
# The character of a positive dual Pieri branch

This calculation gives the full character at every unitary, including
its value at the identity. The ratio of Specht dimensions disappears
when the parent and child characters are divided by their own respective
permutation multiplicities.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ} {μ ν : YoungDiagram}

theorem rep_one : rep n (1 : Frame T) = 1 := by
  exact Words.tensor_one n T

theorem rho_one : rho n (1 : Frame T) = 1 := by
  rw [rho, rep_one, show (1 : Frame T).val = 1 from rfl, Matrix.conjTranspose_one,
    Matrix.transpose_one, Matrix.one_kronecker_one]

theorem arm_compression (r : Fin (n+1)) (ν : YoungDiagram) :
    (arm T n r)ᴴ * amp T (schur T (n+1) ν) * arm T n r =
      (lastPort T n)ᴴ * amp T (schur T (n+1) ν) * lastPort T n := by
  have hc : Commute (amp T (schur T (n+1) ν)) (onPorts T (n+1) (shift r)) :=
    (schur_perm T (n+1) ν (shift r)).map (amp T)
  rw [arm, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (amp T (schur T (n+1) ν)), hc.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc (lastPort T n)ᴴ, onPorts_unitary,
    ← Matrix.mul_assoc (onPorts T (n+1) _), ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mul]

variable [Nonempty T]

theorem arm_character (hμ : μ.card = n) (hb : Branch μ ν) (r : Fin (n+1)) (U : Frame T) :
    (amp T (schur T (n+1) ν) * (arm T n r * schur T n μ * (arm T n r)ᴴ) * rho (n+1) U).trace =
      ((weyl (Fintype.card T) ν : ℂ) / ((Fintype.card T : ℂ) * weyl (Fintype.card T) μ)) *
        (schur T n μ * rep n U).trace := by
  have hs :
      (arm T n r)ᴴ * amp T (schur T (n+1) ν) * arm T n r * schur T n μ =
      ((weyl (Fintype.card T) ν : ℂ) / ((Fintype.card T : ℂ) * weyl (Fintype.card T) μ)) •
        schur T n μ := by
    rw [arm_compression]
    exact lastPort_ratio hμ hb
  rw [Matrix.mul_assoc, Matrix.mul_assoc (arm T n r * _), arm_rho,
    ← Matrix.mul_assoc _ (rep n U), ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (arm T n r)ᴴ]
  simp only [← Matrix.mul_assoc]
  rw [hs, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem positive_trace (hn : n < Fintype.card T) (hμ : μ.card = n) (hb : Branch μ ν)
    (U : Frame T) :
    (positive T n μ ν * rho (n+1) U).trace =
      ((specht ν : ℂ) / specht μ) * (schur T n μ * rep n U).trace := by
  have hd : μ.colLen 0 ≤ Fintype.card T := (colLen_le μ 0).trans (by omega)
  have hr := hook_ratio (d := Fintype.card T) Fintype.card_pos hd hb
  rw [hμ] at hr
  have hw : (weyl (Fintype.card T) ν : ℂ) / ((Fintype.card T : ℂ) * weyl (Fintype.card T) μ) =
      (Bell.level (Fintype.card T) μ ν : ℂ) * specht ν /
        (((n : ℂ) + 1) * specht μ) := by
    simpa only [Bell.level, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_one] using congrArg Complex.ofReal hr
  have hp := Complex.ofReal_ne_zero.mpr (level_pos hn hμ hb).ne'
  have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
  have hc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
  rw [positive, Matrix.smul_mul, Matrix.trace_smul, transport_arms, Matrix.sum_mul,
    Matrix.trace_sum]
  simp only [arm_character hμ hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, hw, smul_eq_mul]
  field_simp

theorem positive_dimension (hn : n < Fintype.card T) (hμ : μ.card = n) (hb : Branch μ ν) :
    (positive T n μ ν).trace = (weyl (Fintype.card T) μ : ℂ) * specht ν := by
  have h := positive_trace hn hμ hb (1 : Frame T)
  rw [rho_one, rep_one, Matrix.mul_one, Matrix.mul_one, schur_trace hμ] at h
  have hf : (specht μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (specht_pos μ).ne'
  rw [h]
  field_simp

end QuantumSwitch.Haar.Dual
