import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Basic.Complex.Basic

/-! # Degree bookkeeping for holomorphic matrix coefficients -/

open MvPolynomial
noncomputable section
namespace QuantumSwitch.Haar

variable {σ : Type} {p q : MvPolynomial σ ℂ} {n : ℕ}

/-- Induction within each degree, adjoining one variable in the last step. -/
theorem graded_induction {P : ℕ → MvPolynomial σ ℂ → Prop}
    (h₀ : ∀ n, P n 0) (hc : ∀ c, P 0 (C c))
    (ha : ∀ n p q, P n p → P n q → P n (p+q))
    (hs : ∀ n (c : ℂ) p, P n p → P n (c • p))
    (hx : ∀ n i p, p.IsHomogeneous n → P n p → P (n+1) (X i * p))
    (hp : p.IsHomogeneous n) : P n p := by
  induction n generalizing p with
  | zero =>
    rw [← mem_homogeneousSubmodule,homogeneousSubmodule_zero,Submodule.mem_one,
      MvPolynomial.algebraMap_eq] at hp
    obtain ⟨c,rfl⟩ := hp
    exact hc c
  | succ n ih =>
    rw [← mem_homogeneousSubmodule,← homogeneousSubmodule_one_pow,pow_succ',
      homogeneousSubmodule_one_pow,homogeneousSubmodule_one_eq_span_X] at hp
    refine Submodule.mul_induction_on hp ?_ (ha (n+1))
    intro m hm p hp
    induction hm using Submodule.span_induction with
    | mem m hm => obtain ⟨i,rfl⟩ := hm; exact hx n i p hp (ih hp)
    | zero => rw [zero_mul];exact h₀ _
    | add m l _ _ hm hl => rw [add_mul];exact ha _ _ _ hm hl
    | smul c m _ hm => rw [smul_mul_assoc];exact hs _ _ _ hm

theorem homogeneous_smul (hp : p.IsHomogeneous n) (c : ℂ) : (c • p).IsHomogeneous n :=
  (homogeneousSubmodule σ ℂ n).smul_mem c hp

theorem homogeneous_X_mul (i : σ) (hp : p.IsHomogeneous n) :
    (X i * p).IsHomogeneous (n+1) := by
  rw [Nat.add_comm]
  exact (isHomogeneous_X _ _).mul hp

theorem pderiv_smul (i : σ) (c : ℂ) (p : MvPolynomial σ ℂ) :
    pderiv i (c • p) = c • pderiv i p := (pderiv i).toLinearMap.map_smul c p

theorem homogeneous_derivative (i : σ) (hp : p.IsHomogeneous n) :
    (pderiv i p).IsHomogeneous (n-1) ∧ (n = 0 → pderiv i p = 0) := by
  classical
  refine graded_induction (P := fun m p => (pderiv i p).IsHomogeneous (m-1) ∧
    (m = 0 → pderiv i p = 0)) ?_ ?_ ?_ ?_ ?_ hp
  · intro m; rw [map_zero]; exact ⟨isHomogeneous_zero _ _ _,fun _ => rfl⟩
  · intro c; rw [pderiv_C]; exact ⟨isHomogeneous_zero _ _ _,fun _ => rfl⟩
  · intro m p q hp hq
    rw [map_add]
    exact ⟨hp.1.add hq.1,fun h => by rw [hp.2 h,hq.2 h,add_zero]⟩
  · intro m c p hp
    rw [pderiv_smul]
    exact ⟨homogeneous_smul hp.1 c,fun h => by rw [hp.2 h,smul_zero]⟩
  intro m j p hp ih
  refine ⟨?_,by omega⟩
  rw [pderiv_mul,Nat.add_sub_cancel]
  apply IsHomogeneous.add
  · by_cases he : j = i
    · subst j; rw [pderiv_X_self,one_mul];exact hp
    rw [pderiv_X_of_ne he,zero_mul];exact isHomogeneous_zero _ _ _
  cases m with
  | zero => rw [ih.2 rfl,mul_zero];exact isHomogeneous_zero _ _ _
  | succ m => exact homogeneous_X_mul j ih.1

end QuantumSwitch.Haar
