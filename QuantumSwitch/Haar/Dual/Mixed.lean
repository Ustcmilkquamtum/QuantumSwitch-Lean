import QuantumSwitch.Haar.Dual.Compression

/-!
# Trace-free mixed twirl

On the common contraction kernel the ordinary resolvent loses all
moved-letter terms. The surviving inverse is the stabilizer coefficient
evaluated separately on each Young diagram.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ}

theorem fixed_offset (g : Perm (Fin n)) :
    Commute (amp T (wires T n g)) (leg (offset T n d)) := by
  have h : Commute (wires T (n+1) (fixLast n g)) (offset T n d) := by
    unfold offset
    refine ((Commute.one_right _).smul_right _).add_right (perm_X _ (by simp) ?_)
    intro i
    induction i using Fin.lastCases <;> simp
  rw [show amp T (wires T n g) = leg (wires T (n+1) (fixLast n g)) from (leg_fix g).symm]
  exact h.map leg

theorem cycle_offset :
    Commute (amp T (cycle T n)) (leg (offset T n d)) := by
  unfold Commute SemiconjBy cycle
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  exact sum_congr rfl fun g _ => congrArg (_ • ·) (fixed_offset g).eq

theorem analyze_trace (A : CMatrix (Words (n+1) T)) (N : CMatrix (Space T n)) :
    (Aᴴ * leg.symm (flip N)).trace = ((flip (leg A))ᴴ * N).trace := by
  rw [← leg_trace, map_mul, leg_star, AlgEquiv.apply_symm_apply, ← flip_trace, flip_star]

variable [Nonempty T]

theorem analyze_mixed (N : CMatrix (Space T n)) (hs : Q T n * N = N) :
    leg (analyze (leg.symm (flip N))) = amp T (analyze (close N)) := by
  rw [analyze, ← Equiv.sum_comp (cosets n), Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    map_add]
  have h0 (i : Fin n) (g : Perm (Fin n)) :
      ((wires T (n+1) (cosets n (i.castSucc,g)))ᴴ * leg.symm (flip N)).trace = 0 := by
    rw [analyze_trace, ← hs, ← Matrix.mul_assoc]
    have he := congrArg Matrix.conjTranspose (Q_moved (T := T) i g)
    rw [Matrix.conjTranspose_mul, Q_star, Matrix.conjTranspose_zero] at he
    rw [he, Matrix.zero_mul, Matrix.trace_zero]
  simp only [h0, zero_smul, sum_const_zero, map_zero, zero_add, analyze, map_sum, map_smul]
  refine sum_congr rfl fun g _ => ?_
  rw [analyze_trace, flip_fixed, amp_star, ← close_trace, close_left, cosets_leg,
    Bell.shift_last, map_one, map_one, Matrix.one_mul]

def mixed (N : CMatrix (Space T n)) : CMatrix (Space T n) :=
  flip (leg (Yoshida.mean (leg.symm (flip N))))

theorem Q_mixed (N : CMatrix (Space T n)) : Commute (Q T n) (mixed N) :=
  Q_algebra (Yoshida.mean_in_algebra _)

theorem mixed_inverse (hn : n < Fintype.card T) (N : CMatrix (Space T n))
    (hs : Q T n * N = N) :
    mixed N = flip (leg (inverse T n (Fintype.card T))) * amp T (Yoshida.mean (close N)) := by
  have he : Yoshida.mean (leg.symm (flip N)) =
      inverse T n (Fintype.card T) * leg.symm (amp T (Yoshida.mean (close N))) := by
    apply cycle_cancel
    rw [cycle_mean]
    apply leg.injective
    rw [analyze_mixed _ hs, map_mul, map_mul, AlgEquiv.apply_symm_apply, cycle_step,
      ← cycle_offset.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (leg (offset T n _)),
      ← map_mul, inverse_right hn, map_one, Matrix.one_mul, ← map_mul, cycle_mean]
  rw [mixed, he, map_mul, AlgEquiv.apply_symm_apply, flip_right]

theorem mixed_compression (hn : n < Fintype.card T) (N : CMatrix (Space T n))
    (hs : Q T n * N = N) :
    Q T n * mixed N = Q T n * amp T (coefficient T n * Yoshida.mean (close N)) := by
  rw [mixed_inverse hn N hs, ← Matrix.mul_assoc, compressed_inverse hn, Matrix.mul_assoc,
    map_mul]

end QuantumSwitch.Haar.Dual
