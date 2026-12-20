import QuantumSwitch.Haar.Dual.Cycle
import QuantumSwitch.Young.Bell.Assembly

/-!
# The conjugate-times-polynomial representation

Each Bell arm intertwines the ordinary action in degree n with the
mixed action in degree n+1.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

abbrev rep (n : ℕ) (U : Matrix.unitaryGroup T ℂ) := (Yoshida.parallelUnitary n U).val

def rho (n : ℕ) (U : Matrix.unitaryGroup T ℂ) : CMatrix (Space T n) :=
  (U.valᴴ)ᵀ ⊗ₖ rep n U

variable (U : Matrix.unitaryGroup T ℂ)

theorem rep_apply (x y : Words n T) :
    rep n U x y = ∏ i, U.val (x i) (y i) := rfl

theorem rep_last (x : Words (n+1) T) (b : T) (y : Words n T) :
    rep (n+1) U x (snoc b y) =
      rep n U (trim x) y * U.val (x (Fin.last n)) b := by
  rw [rep_apply, Fin.prod_univ_castSucc]
  simp only [snoc_last, snoc_cast]
  rfl

theorem leg_rep :
    leg (rep (n+1) U) = U.val ⊗ₖ rep n U := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [leg_apply, rep_last, snoc_last, Matrix.kroneckerMap_apply, mul_comm]
  have he : trim (snoc a x) = x := funext (snoc_cast _ _)
  rw [he]

theorem rep_star : rep n U⁻¹ = (rep n U)ᴴ := by
  ext x y
  change (∏ i, star (U.val (y i) (x i))) = star (∏ i, U.val (y i) (x i))
  simp

theorem rep_perm (g : Perm (Fin n)) : Commute (wires T n g) (rep n U) :=
  Yoshida.perm_parallel_commute g U

theorem rho_apply (a b : T) (x y : Words n T) :
    rho n U (a,x) (b,y) = star (U.val a b) * rep n U x y := rfl

theorem rho_star : rho n U⁻¹ = (rho n U)ᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [rho_apply, rep_star, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    rho_apply, star_mul, mul_comm]
  rfl

theorem rho_unitary : rho n U * (rho n U)ᴴ = 1 := by
  rw [← rho_star, rho, rho, ← Matrix.mul_kronecker_mul, rep_star]
  have he : (U.valᴴ)ᵀ * ((U⁻¹).valᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.conjTranspose_mul]
    have hu : U.val * (U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel U)
    rw [hu, Matrix.conjTranspose_one, Matrix.transpose_one]
  have hv : rep n U * (rep n U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Yoshida.parallelUnitary n U).property
  rw [he, hv, Matrix.one_kronecker_one]

theorem rho_perm (g : Perm (Fin n)) :
    Commute (amp T (wires T n g)) (rho n U) := by
  change ((1 : CMatrix T) ⊗ₖ wires T n g) * ((U.valᴴ)ᵀ ⊗ₖ rep n U) =
    ((U.valᴴ)ᵀ ⊗ₖ rep n U) * ((1 : CMatrix T) ⊗ₖ wires T n g)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (rep_perm U g).eq]

theorem rho_last (n : ℕ) :
    rho (n+1) U * lastPort T n = lastPort T n * rep n U := by
  ext ⟨a,x⟩ y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [rho_apply, lastPort_snoc, mul_ite, ite_mul, mul_zero, zero_mul,
    Fintype.sum_ite_eq', show ∀ b : T, (splitEnd T n).symm (b,y) = snoc b y from fun _ => rfl,
    rep_last]
  have hu : (∑ b, U.val (x (Fin.last n)) b * star (U.val a b)) =
      if a = x (Fin.last n) then 1 else 0 := by
    have h : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      eq_comm (a := a)] using congrArg (fun M => M (x (Fin.last n)) a) h
  have hsum : ∀ b, star (U.val a b) * (rep n U (trim x) y * U.val (x (Fin.last n)) b) *
      (Real.sqrt (Fintype.card T) : ℂ)⁻¹ =
      U.val (x (Fin.last n)) b * star (U.val a b) *
        ((Real.sqrt (Fintype.card T) : ℂ)⁻¹ * rep n U (trim x) y) := fun _ => by ring
  simp only [hsum, ← Finset.sum_mul, hu, (splitEnd T n).eq_symm_apply, splitEnd_apply]
  by_cases h : a = x (Fin.last n)
  · simp [h]
  · simp [h, Ne.symm h]

theorem rho_arm (r : Fin (n+1)) :
    rho (n+1) U * arm T n r = arm T n r * rep n U := by
  have h : Commute (onPorts T (n+1) (shift r)) (rho (n+1) U) := rho_perm U _
  rw [arm, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, rho_last, Matrix.mul_assoc]

theorem arm_rho (r : Fin (n+1)) :
    (arm T n r)ᴴ * rho (n+1) U = rep n U * (arm T n r)ᴴ := by
  have h := congrArg Matrix.conjTranspose (rho_arm U⁻¹ r)
  simpa only [rho_star, rep_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    using h

end QuantumSwitch.Haar.Dual
