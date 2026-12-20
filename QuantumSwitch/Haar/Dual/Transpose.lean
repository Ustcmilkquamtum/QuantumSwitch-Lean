import QuantumSwitch.Haar.Dual.Cycle

/-!
# Distinguished-leg partial transpose

This identifies the conjugate tensor twirl with a partial transpose
of the ordinary twirl, and turns each moved-leg transposition into a
Bell insertion followed by its adjoint.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def flip : CMatrix (Space T n) →ₗ[ℂ] CMatrix (Space T n) where
  toFun M := Matrix.of fun a b => M (b.1,a.2) (a.1,b.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [DecidableEq T] in
theorem flip_apply (M : CMatrix (Space T n)) (a b : T) (x y : Words n T) :
    flip M (a,x) (b,y) = M (b,x) (a,y) := rfl

omit [Fintype T] [DecidableEq T] in
theorem flip_flip (M : CMatrix (Space T n)) : flip (flip M) = M := rfl

omit [Fintype T] [DecidableEq T] in
theorem flip_star (M : CMatrix (Space T n)) : flip Mᴴ = (flip M)ᴴ := rfl

omit [DecidableEq T] in
theorem flip_trace (M N : CMatrix (Space T n)) :
    (flip M * N).trace = (M * flip N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    flip_apply]
  conv_lhs =>
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

theorem flip_amp (X : CMatrix (Words n T)) : flip (amp T X) = amp T X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [flip_apply, amp_apply, eq_comm (a := b)]

theorem flip_left (M : CMatrix (Space T n)) (X : CMatrix (Words n T)) :
    flip (amp T X * M) = amp T X * flip M := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [flip_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, amp_apply, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq, flip_apply]

theorem flip_right (M : CMatrix (Space T n)) (X : CMatrix (Words n T)) :
    flip (M * amp T X) = flip M * amp T X := by
  apply Matrix.conjTranspose_injective
  rw [← flip_star, Matrix.conjTranspose_mul, amp_star, flip_left,
    Matrix.conjTranspose_mul, amp_star, flip_star]

omit [Fintype T] [DecidableEq T] in
theorem update_iff (i : Fin n) (a : T) (x y : Words n T) :
    x = Function.update y i a ↔ a = x i ∧ Bell.restrict T i x = Bell.restrict T i y := by
  constructor
  · rintro rfl
    exact ⟨by simp, funext fun j => by simp [Bell.restrict, j.2]⟩
  · rintro ⟨rfl,h⟩
    ext j
    by_cases hj : j = i
    · simp [hj]
    · rw [Function.update_of_ne hj]
      exact congrFun h ⟨j,hj⟩

theorem flip_shift [Nonempty T] (i : Fin n) :
    flip (leg (wires T (n+1) (shift i.castSucc))) =
      (Fintype.card T : ℂ) • (J T i * (J T i)ᴴ) := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := by positivity
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card T))
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [flip_apply, leg_shift, update_iff, Matrix.smul_apply, Matrix.mul_apply]
  by_cases ha : a = x i
  · by_cases hb : b = y i
    · simp only [J_entry, Matrix.conjTranspose_apply, ha, hb, true_and, ite_mul,
        zero_mul, Fintype.sum_ite_eq, smul_eq_mul]
      by_cases h : Bell.restrict T i x = Bell.restrict T i y
      · rw [ite_eq_left h, ite_eq_left h.symm, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          ← mul_inv, ← sq, hs, mul_inv_cancel₀ hd]
      · simp [h, Ne.symm h]
    · simp [ha,hb]
  · simp [ha]

end QuantumSwitch.Haar.Dual
