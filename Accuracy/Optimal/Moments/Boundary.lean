import Accuracy.Optimal.Moments.Variation

/-! # Two exterior factors in the remainder -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {D : ℝ} {J : Op H Y Y} {L : Matrix Y X ℂ}

theorem delta_numeric (hh : 0 ≤ t) (hn : (n:ℝ)*a ≤ 1/2) :
    2*n*t*(1+a) + t ≤ 2*((n+1:ℕ):ℝ)*t := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hn hh,hh]

theorem rem_numeric (n : ℕ) (t : ℝ) :
    (n*t)^2 + 2*n*t*t ≤ (((n+1:ℕ):ℝ)*t)^2 := by
  push_cast
  nlinarith only [sq_nonneg t]

namespace Mixed

theorem delta {n : ℕ} (hJ : Product A 1 a J)
    (hb : Product A 1 t ((spect H L)ᴴ * J)) (hd : 0 ≤ D)
    (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) :
    Mixed A P D (X := Y) (Y := X) n (2*n*(4*D*t))
      ((spect H L)ᴴ * deltaPow (liftOp Y P) J n) := by
  have ha := hJ.pos
  have ht := hb.pos
  induction n,hn using Nat.le_induction with
  | base =>
    rw [delta_one]
    exact (of_product hb).pay (by push_cast; nlinarith [mul_nonneg hd ht])
  | succ n _ ih =>
    have hz : (n:ℝ)*(4*D*a) ≤ 1/2 := by
      push_cast at hs
      linarith [show 0 ≤ 4*D*a by positivity]
    rw [delta_succ,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc]
    have he : (spect H L)ᴴ * liftOp Y P ^ n = liftOp X P ^ n * (spect H L)ᴴ := by
      rw [spect_adj,spect_move_pow]
    rw [he,Matrix.mul_assoc (liftOp X P ^ n)]
    have hh := ((ih hz).mul ((generator _).add (of_product hJ)) hd).add
      ((pure_power X hd n).letter hb)
    rw [one_mul] at hh
    exact hh.pay (delta_numeric (by positivity) hz)

theorem exterior {n : ℕ} (hJ : Product A 1 a J) (hself : Jᴴ = J)
    (hb : Product A 1 t (J * spect H L)) (hd : 0 ≤ D)
    (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) :
    Mixed A P D (X := X) (Y := X) n ((n*(4*D*t))^2)
      ((spect H L)ᴴ * remainder (liftOp Y P) J n * spect H L) := by
  have ha := hJ.pos
  have hc := hb.adj
  rw [Matrix.conjTranspose_mul,hself] at hc
  induction n,hn using Nat.le_induction with
  | base =>
    rw [rem_one,Matrix.mul_zero,Matrix.zero_mul]
    exact (nil X X hd).pay (sq_nonneg _)
  | succ n hn ih =>
    have hz : (n:ℝ)*(4*D*a) ≤ 1/2 := by
      push_cast at hs
      linarith [show 0 ≤ 4*D*a by positivity]
    rw [rem_succ,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (liftOp Y P),
      ← spect_move L P,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ J]
    exact ((ih hz).power.add ((delta hJ hc hd hz hn).letter hb)).pay (rem_numeric _ _)

end Mixed

end QuantumSwitch.Accuracy.Optimal.Moments
