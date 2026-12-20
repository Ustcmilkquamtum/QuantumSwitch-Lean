import QuantumSwitch.Haar.Dual.Derivative
import QuantumSwitch.Haar.Dual.FormalShapes

/-!
# A single conjugate entry and the index-pair selection

The normalized Bell contraction of a matrix unit tensored with M
selects one index pair from M and divides by the ambient dimension.
The permutation symmetry makes the selection independent of the port.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T K : Type} [Fintype T] [DecidableEq T] {n : ℕ}
  (ι : K ↪ T) {μ ν : YoungDiagram}

def attach (M : CMatrix (Words n T)) (a b : T) : CMatrix (Space T n) :=
  Matrix.single a b 1 ⊗ₖ M

theorem attach_coeff (M : CMatrix (Words n T)) (a b : T) :
    coeff (rho n) (attach M a b) =
      fun U => conj (U.val a b) * coeff (rep n) M U := by
  funext U
  simp only [coeff, attach, rho, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single,
    star_one, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_single_mul,
    one_smul, Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]

omit [Fintype T] in
theorem attach_selected {M : CMatrix (Words n T)} (h : Columns ι M) (a b : T) :
    SelectedColumns ι (attach M a b) := by
  intro p c y hy
  simp only [attach, Matrix.kroneckerMap_apply, h _ _ hy, mul_zero]

theorem attach_equivariant {M : CMatrix (Words n T)} (hc : Symmetric M) (a b : T) :
    Equivariant (attach M a b) := by
  intro g
  change (Matrix.single a b 1 ⊗ₖ M) * ((1 : CMatrix T) ⊗ₖ wires T n g) =
    ((1 : CMatrix T) ⊗ₖ wires T n g) * (Matrix.single a b 1 ⊗ₖ M)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    (hc g).eq]

theorem attach_sector {M : CMatrix (Words n T)} (hs : schur T n ν * M = M) (a b : T) :
    amp T (schur T n ν) * attach M a b = attach M a b := by
  change ((1 : CMatrix T) ⊗ₖ schur T n ν) * (Matrix.single a b 1 ⊗ₖ M) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hs]
  rfl

theorem remove_last {M : CMatrix (Space T (n+1))} (hc : Equivariant M)
    (hs : amp T (schur T (n+1) ν) * M = M) (r : Fin (n+1)) :
    remove M ν r = (lastPort T n)ᴴ * M * lastPort T n := by
  have he : Commute M (onPorts T (n+1) (shift r)) := hc _
  rw [remove, Matrix.mul_assoc, ← Matrix.mul_assoc (amp T _), hs, arm,
    Matrix.conjTranspose_mul, ← Matrix.mul_assoc M, he.eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc (lastPort T n)ᴴ, onPorts_unitary,
    ← Matrix.mul_assoc (onPorts T (n+1) _), ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem attach_last [Nonempty T] (M : CMatrix (Words (n+1) T)) (a b : T) :
    (lastPort T n)ᴴ * attach M a b * lastPort T n =
      (Fintype.card T : ℂ)⁻¹ • pick M a b := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card T))
  ext x y
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, lastPort_snoc, apply_ite, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
    Fintype.sum_ite_eq', Matrix.mul_apply, Fintype.sum_prod_type, mul_zero]
  simp only [attach, Matrix.kroneckerMap_apply, Matrix.single_apply, ite_and, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq,
    Matrix.smul_apply, smul_eq_mul, pick, Matrix.submatrix_apply, snoc]
  rw [← hs, ← inv_pow]
  ring

theorem remove_attach [Nonempty T] {M : CMatrix (Words (n+1) T)}
    (hc : Symmetric M) (hs : schur T (n+1) ν * M = M) (a b : T) (r : Fin (n+1)) :
    remove (attach M a b) ν r = (Fintype.card T : ℂ)⁻¹ • pick M a b := by
  rw [remove_last (attach_equivariant hc a b) (attach_sector hs a b), attach_last]

theorem pick_zero {M : CMatrix (Words (n+1) T)} (hc : Symmetric M)
    (hs : schur T (n+1) ν * M = M) (hb : ¬Branch μ ν) (a b : T) :
    pick M a b * schur T n μ = 0 := by
  have hs' : M * schur T (n+1) ν = M :=
    (mean_commute hc (schur_algebra _ _ _)).eq.trans hs
  have he : leg M * amp T (schur T n μ) = 0 := by
    calc
      _ = leg (M * schur T (n+1) ν) * amp T (schur T n μ) := by rw [hs']
      _ = _ := by rw [map_mul, Matrix.mul_assoc, ← edge, edge_zero hb, Matrix.mul_zero]
  ext x y
  have h := congrArg (fun B => B (a,x) (b,y)) he
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, amp_apply, mul_ite, mul_zero,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq', leg_apply] at h
  exact h

end QuantumSwitch.Haar.Dual
