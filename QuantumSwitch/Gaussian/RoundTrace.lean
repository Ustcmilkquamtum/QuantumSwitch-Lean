import QuantumSwitch.Gaussian.Round

/-! # The centered trace is a sum of Wick products with no common fixed points -/

open Matrix Finset MeasureTheory Equiv
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

theorem centered_integrable {A I J : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (a b : A → I) (c d : A → J) :
    Integrable (fun z => ∏ t, (paired a b c d z t - diagonal a b c d t)) (joint I J) := by
  simp_rw [prod_sub (paired a b c d _) (diagonal a b c d) univ]
  exact integrable_finsetSum _ fun S _ =>
    ((paired_integrable a b c d (univ \ S)).const_mul ((-1 : ℂ)^S.card)).mul_const
      (∏ t ∈ S, diagonal a b c d t)

variable {K R : Type} [DecidableEq K] [DecidableEq R] {p : ℕ}

abbrev Lab (R : Type) (p : ℕ) := Fin p → R × R
abbrev Internal (K : Type) (p : ℕ) := Fin p → Round K

def stepWord (s : Lab R p) (q : Internal K p) (z : Draw K R × Draw K R) : ℂ :=
  ∏ t, (jointTerm z (s t) (s (finRotate p t)) (q t) -
    selfTerm (s t) (s (finRotate p t)) (q t))

def coupling (s : Lab R p) (q : Internal K p) (σ τ : Perm (Fin p)) : ℂ :=
  matchWeight (fun t => xi (q t) (s t)) (fun t => xo (q t) (s (finRotate p t))) σ *
    matchWeight (fun t => yi (q t) (s t)) (fun t => yo (q t) (s (finRotate p t))) τ

variable [Fintype K] [Fintype R]

theorem step_integrable (s : Lab R p) (q : Internal K p) :
    Integrable (stepWord s q) (doubles ((K × R) × K)) :=
  centered_integrable (fun t => xi (q t) (s t)) (fun t => xo (q t) (s (finRotate p t)))
    (fun t => yi (q t) (s t)) (fun t => yo (q t) (s (finRotate p t)))

open Classical in
theorem step_mean (s : Lab R p) (q : Internal K p) :
    (∫ z, stepWord s q z ∂doubles ((K × R) × K)) =
      ∑ σ, ∑ τ, if survives σ τ then coupling s q σ τ else 0 :=
  centered_wick (fun t => xi (q t) (s t)) (fun t => xo (q t) (s (finRotate p t)))
    (fun t => yi (q t) (s t)) (fun t => yo (q t) (s (finRotate p t)))

def centeredTrace (p : ℕ) (z : Draw K R × Draw K R) : ℂ := (centeredGram z ^ p).trace

theorem closed_expansion (hp : 0 < p) (z : Draw K R × Draw K R) :
    centeredTrace p z = ∑ s : Lab R p, ∑ q : Internal K p, stepWord s q z := by
  rw [centeredTrace,power_trace _ hp]
  simp only [centered_entry,Fintype.prod_sum,stepWord]

theorem trace_integrable (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    (hp : 0 < p) : Integrable (centeredTrace p) (doubles ((K × R) × K)) := by
  rw [show centeredTrace p (K := K) (R := R) = _ from funext (closed_expansion hp)]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun q _ => step_integrable s q

theorem interchange {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := sum_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (C × D)))
    (f := fun x y => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using h

open Classical in
theorem centered_expansion (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    (hp : 0 < p) :
    (∫ z, centeredTrace p z ∂doubles ((K × R) × K)) =
      ∑ σ : Perm (Fin p), ∑ τ, if survives σ τ then
        ∑ s : Lab R p, ∑ q : Internal K p, coupling s q σ τ else 0 := by
  simp_rw [closed_expansion hp]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun q _ => step_integrable s q))]
  simp_rw [integral_finsetSum _ (fun q _ => step_integrable _ q),step_mean]
  rw [interchange]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  by_cases h : survives σ τ <;> simp [h]

end QuantumSwitch.Gaussian
