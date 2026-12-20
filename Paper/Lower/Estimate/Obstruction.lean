import Paper.Lower.Estimate.Limit

/-! # A uniform positive lower constant from the finite inequalities -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Estimate

/-- Each test uses the same error tolerance, independently of the rank
fraction and of the dimension. -/
def Tested (ε G C O : ℝ) (d q : ℕ) : Prop :=
  ∀ (r j : ℕ) (t : ℝ), 1000 ≤ r → r ≤ d → Admissible ε t t C d r q j →
    Formula ε t t G C O d r q j

variable {d q : ℕ → ℕ} {ε G C O : ℝ}

theorem half_le (hf : ∀ t : ℝ, 0 < t → t ≤ 1/2 → LimitFormula ε G O t) : 1/2 ≤ ε := by
  let f := fun t : ℝ => (1-t)^2 * (1-2*t^2) - (1-(1-t)^2+2*ε) * (1+G*t)
  let g := fun t : ℝ => 70 * (t+t) * (1+G*t+Haar.errorConst O*t^2) + 2*Haar.errorConst O*t
  have h₁ : Continuous f := by unfold f; fun_prop
  have h₂ : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t := by
    have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hu] with t ht ht'
    exact hf t ht ht'.le
  have hz := le_of_tendsto_of_tendsto
    (h₁.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (h₂.continuousWithinAt (s := Set.Ioi 0) (x := 0)) he
  norm_num [f,g] at hz
  linarith

theorem Subquadratic.obstruction (h : Subquadratic d q) (h₀ : 0 ≤ ε)
    (hc : ∀ n, Tested ε G C O (d n) (q n)) : 1/2 ≤ ε := by
  apply half_le (G := G) (O := O)
  intro t ht hu
  have hr := fraction_large h.dim ht
  refine h.limit (C := C) ht hr (fraction_large hr ht) (fraction_ratio h.dim ht)
    (fraction_ratio hr ht) ?_
  filter_upwards [h.admissible h₀ C ht hu] with n hn
  exact hc n _ _ _ hn.1 hn.2.1 hn.2.2

theorem uniform (G C O : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, Tested ε G C O d q →
      c * (d:ℝ)^2 ≤ q := by
  by_contra! hf
  choose d hd q hq hlt using fun n : ℕ =>
    hf (1/((n:ℝ)+1)) (by positivity) (n+1)
  have hdim : Tendsto d atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hd n))
    tendsto_id
  have hb (n : ℕ) : q n ≤ d n ^ 2 := by
    have hn : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    exact_mod_cast (hlt n).le.trans (mul_le_of_le_one_left (sq_nonneg _) hn)
  have hr : Tendsto (fun n => (q n:ℝ)/(d n:ℝ)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) ?_
    intro n
    have hh : 0 < d n := (Nat.succ_pos n).trans_le (hd n)
    exact (div_le_iff₀ (by positivity : 0 < (d n:ℝ)^2)).mpr (hlt n).le
  exact h₁.not_ge (Subquadratic.obstruction ⟨hdim,hb,hr⟩ h₀ hq)

end QuantumSwitch.Paper.Lower.Estimate
