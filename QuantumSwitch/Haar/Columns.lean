import QuantumSwitch.Haar.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Column replacements on homogeneous matrix polynomials -/

open MvPolynomial Finset
noncomputable section
namespace QuantumSwitch.Haar

abbrev Poly (E K : Type) := MvPolynomial (E × K) ℂ

variable {E K : Type} [Fintype E]
  {p : Poly E K} {n : ℕ}

/-- Replace a chosen column j by column i in one factor at a time. -/
def R (i j : K) : Poly E K →ₗ[ℂ] Poly E K where
  toFun f := ∑ a, X (a,i) * pderiv (a,j) f
  map_add' := by
    intro f g
    simp only [map_add,mul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [pderiv_smul,mul_smul_comm, RingHom.id_apply,smul_sum]

theorem R_apply (i j : K) (f : Poly E K) :
    R i j f = ∑ a : E, X (a,i) * pderiv (a,j) f := rfl

theorem R_mul (i j : K) (f g : Poly E K) :
    R i j (f*g) = R i j f * g + f * R i j g := by
  rw [R_apply,R_apply,R_apply,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [pderiv_mul]
  ring

theorem R_X [DecidableEq E] [DecidableEq K] (i j : K) (a : E) (l : K) :
    R i j (X (a,l) : Poly E K) = if j = l then X (a,i) else 0 := by
  rw [R_apply]
  simp [pderiv_X,Pi.single_apply,ite_and,mul_ite,eq_comm (a := l)]

theorem R_C (i j : K) (z : ℂ) : R i j (C z : Poly E K) = 0 := by
  simp [R_apply]

theorem R_homogeneous (i j : K) (hp : p.IsHomogeneous n) :
    (R i j p).IsHomogeneous n := by
  rw [R_apply]
  apply IsHomogeneous.sum
  intro a _
  have ht := homogeneous_derivative (a,j) hp
  cases n with
  | zero => rw [ht.2 rfl,mul_zero]; exact isHomogeneous_zero _ _ _
  | succ m => exact homogeneous_X_mul _ ht.1

variable [Fintype K]

def square : Poly E K →ₗ[ℂ] Poly E K :=
  ∑ i : K, ∑ j : K, (R i j).comp (R j i)

theorem square_apply (p : Poly E K) :
    square p = ∑ i, ∑ j, R i j (R j i p) := by
  simp only [square,LinearMap.sum_apply,LinearMap.comp_apply]

/-- The right quadratic Casimir with its degree-dependent scalar removed. -/
def casimir (n : ℕ) : Poly E K →ₗ[ℂ] Poly E K :=
  (2 : ℂ)⁻¹ • (square - ((n : ℂ) * Fintype.card K) • LinearMap.id)

theorem casimir_apply (n : ℕ) (p : Poly E K) :
    casimir n p = (2 : ℂ)⁻¹ • (square p - ((n : ℂ) * Fintype.card K) • p) := by
  simp [casimir]

theorem casimir_homogeneous (hp : p.IsHomogeneous n) :
    (casimir n p).IsHomogeneous n := by
  rw [casimir_apply,square_apply]
  apply homogeneous_smul
  refine IsHomogeneous.sub ?_ (homogeneous_smul hp _)
  exact IsHomogeneous.sum _ _ _ (fun _ _ => IsHomogeneous.sum _ _ _ (fun _ _ =>
    R_homogeneous _ _ (R_homogeneous _ _ hp)))

variable [DecidableEq E] [DecidableEq K]

theorem square_mul_X (a : E) (l : K) (p : Poly E K) :
    square (X (a,l) * p) = (Fintype.card K : ℂ) • (X (a,l) * p) +
      (∑ j, X (a,j) * R l j p) + (∑ j, X (a,j) * R l j p) + X (a,l) * square p := by
  rw [square_apply,square_apply]
  have he (i j : K) :
      R i j (R j i (X (a,l) * p)) =
        (if i = l then X (a,l) * p else 0) +
        (if i = l then X (a,j) * R l j p else 0) +
        (if j = l then X (a,i) * R l i p else 0) +
        X (a,l) * R i j (R j i p) := by
    rw [R_mul,map_add,R_mul,R_mul,R_X,R_X]
    by_cases hi : i = l
    · subst i
      rw [ite_eq_left rfl,R_X,ite_eq_left rfl]
      by_cases hj : j = l
      · subst j; simp [add_assoc]
      simp [hj,add_assoc]
    by_cases hj : j = l
    · subst j; simp [hi]
    simp [hi,hj]
  simp_rw [he]
  simp only [sum_add_distrib,← mul_sum]
  rw [Finset.sum_comm (f := fun i j => if i = l then X (a,j) * R l j p else 0)]
  simp [sum_const,Finset.sum_ite_irrel,Algebra.smul_def]

theorem casimir_mul_X (a : E) (l : K) (n : ℕ) (p : Poly E K) :
    casimir (n+1) (X (a,l) * p) =
      X (a,l) * casimir n p + ∑ j, X (a,j) * R l j p := by
  rw [casimir_apply,casimir_apply,square_mul_X,mul_smul_comm,mul_sub,mul_smul_comm,
    Nat.cast_add,Nat.cast_one]
  module

end QuantumSwitch.Haar
