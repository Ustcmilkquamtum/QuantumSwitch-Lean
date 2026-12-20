import QuantumSwitch.Haar.Dual.Resolvent

/-!
# Ordinary contraction of a distinguished leg in the resolvent
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
  {n d k i j : ℕ} {μ ν : YoungDiagram}

def close : CMatrix (T × A) →ₗ[ℂ] CMatrix A where
  toFun M := Matrix.of fun x y => ∑ a, M (a,x) (a,y)
  map_add' M N := by ext; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext; simp [Finset.mul_sum]

omit [DecidableEq T] [Fintype A] [DecidableEq A] in
theorem close_apply (M : CMatrix (T × A)) (x y : A) :
    close M x y = ∑ a, M (a,x) (a,y) := rfl

theorem close_right (M : CMatrix (T × A)) (N : CMatrix A) :
    close (M * amp T N) = close M * N := by
  ext x y
  rw [close_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, amp_apply, mul_ite, mul_zero,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq', close_apply, Finset.sum_mul]
  exact sum_comm

theorem close_left (M : CMatrix (T × A)) (N : CMatrix A) :
    close (amp T N * M) = N * close M := by
  ext x y
  rw [close_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, amp_apply, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq, close_apply, Finset.mul_sum]
  exact sum_comm

omit [DecidableEq T] [DecidableEq A] in
theorem close_trace (M : CMatrix (T × A)) : (close M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, close_apply, Fintype.sum_prod_type]
  exact sum_comm

variable [Nonempty T]

theorem close_leg (B : CMatrix (Words (n+1) T)) :
    close (leg B) = (Fintype.card T : ℂ) •
      ((lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ B) * lastPort T n) := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  symm
  rw [close_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp [lastPort_snoc, mul_lastPort, apply_ite star, ite_mul, leg_apply, snoc]
  rw [mul_left_comm (_ : ℂ)⁻¹, ← pow_two, inv_pow, hs, mul_left_comm, mul_inv_cancel₀ hd, mul_one]

theorem close_edge (hμ : μ.card = n) (ht : μ.colLen 0 ≤ Fintype.card T)
    (h : Adds μ ν (i,j)) :
    close (Dual.edge T n μ ν) = (upward (Fintype.card T) μ i : ℂ) • schur T n μ := by
  rw [Dual.edge, close_right, close_leg, Matrix.smul_mul]
  exact lastPort_partial hμ ht h

theorem close_inverse (hμ : μ.card = n) (hk : μ.colLen 0 ≤ k)
    (ht : μ.colLen 0 ≤ Fintype.card T) (d : ℕ) :
    close (leg (inverse T n d)) * schur T n μ =
      (∑ i ∈ higher μ k, (((d : ℝ) + node μ i : ℝ) : ℂ)⁻¹ *
        (upward (Fintype.card T) μ i : ℂ)) • schur T n μ := by
  rw [← close_right, inverse_rows hμ hk d, map_sum, Finset.sum_smul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, close_edge hμ ht (add_grow ((mem_higher hk).mp hi)), smul_smul]

end QuantumSwitch.Haar.Dual
