import Paper.Lower.Sharp.Sandwich

/-!
# S3.4 from the fixed-(δ,η) bounds

We take the dimension limit first. The two small parameters remain
independent until that limit has been taken.
-/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

variable {d q : ℕ → ℕ} {f : ℕ → ℕ → ℝ → ℝ} {ε G C O : ℝ}

/-- The upper and lower limits refer to the same physical experiment,
for every choice of the fixed noise probability and rank fraction. -/
theorem physical_limits {T : ℕ → Register} {M N : ℕ → ℕ}
    (hd : Tendsto (fun n => Fintype.card (T n)) atTop atTop)
    (hq : Tendsto (fun n => ((M n + N n : ℕ) : ℝ) / (Fintype.card (T n) : ℝ)^2) atTop (𝓝 0))
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (c : ∀ n, SwitchCircuit (T n) (M n) (N n)) (hs : ∀ n, (c n).Simulates ε) :
    ∃ f : ℕ → ℕ → ℝ → ℝ,
      (∀ n r, 1000 ≤ r → r ≤ Fintype.card (T n) → FromCircuit (c n) r (f n r)) ∧
      ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        let S := statistic (fun n => Fintype.card (T n)) f δ η
        1 - 2*ε - 4*η - (2+3*Haar.gramConstant)*δ ≤ liminf S atTop ∧
        liminf S atTop ≤ limsup S atTop ∧
        limsup S atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 := by
  choose f hp hf using fun n => circuit_signal (c n) (hs n)
  refine ⟨f,hp,?_⟩
  intro δ η hδ hδ' hη hη'
  exact signal_limits hd hq he he' Haar.gramConstant_pos.le (by norm_num : (0:ℝ) ≤ 65536)
    hf hδ hδ' hη hη'

private theorem at_zero {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, 0 < t → t ≤ 1 → a t ≤ b t) : a 0 ≤ b 0 := by
  apply le_of_tendsto_of_tendsto
    (ha.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (hb.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu] with t ht ht'
  exact h t ht ht'.le

theorem obstruction (hd : Tendsto d atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ) / (d n:ℝ)^2) atTop (𝓝 0))
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hg : 0 ≤ G) (hc : 0 ≤ C)
    (hf : ∀ n, Sampled ε G C O (d n) (q n) (f n)) : 1/2 ≤ ε := by
  let a := fun δ η : ℝ => 1 - 2*ε - 4*η - (2+3*G)*δ
  let b := fun δ : ℝ => 2 * Haar.errorConst O * δ^2
  have h : a 0 0 ≤ b 0 := by
    apply at_zero (a := fun δ => a δ 0) (b := b) (by unfold a; fun_prop) (by unfold b; fun_prop)
    intro δ hδ hδ'
    apply at_zero (a := a δ) (b := fun _ => b δ) (by unfold a; fun_prop) continuous_const
    intro η hη hη'
    have hl := signal_limits hd hq he he' hg hc hf hδ hδ' hη hη'
    exact hl.1.trans (hl.2.1.trans hl.2.2)
  norm_num [a,b] at h
  linarith

theorem uniform (O : ℝ) (he : 0 ≤ ε) (he' : ε < 1/2) (hg : 0 ≤ G) (hc : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ q : ℕ, ∀ f : ℕ → ℝ → ℝ,
      Sampled ε G C O d q f → c * (d:ℝ)^2 ≤ q := by
  by_contra! hf
  choose d hd q f hq hlt using fun n : ℕ =>
    hf (1/((n:ℝ)+1)) (by positivity) (n+1)
  have hdim : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun n => (Nat.le_succ n).trans (hd n)) tendsto_id
  have hr : Tendsto (fun n => (q n:ℝ)/(d n:ℝ)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by positivity) ?_
    intro n
    have hh : 0 < d n := (Nat.succ_pos n).trans_le (hd n)
    exact (div_le_iff₀ (by positivity : 0 < (d n:ℝ)^2)).mpr (hlt n).le
  exact he'.not_ge (obstruction hdim hr he (by linarith) hg hc hq)

theorem quadratic (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      ∀ {M N : ℕ} (C : SwitchCircuit T M N), C.Simulates ε →
        c * (Fintype.card T : ℝ)^2 ≤ ((M+N : ℕ) : ℝ) := by
  obtain ⟨c,hc,d₀,hl⟩ := uniform 2560024 h₀.le h₁ Haar.gramConstant_pos.le
    (by norm_num : (0:ℝ) ≤ 65536)
  refine ⟨c,hc,d₀,?_⟩
  intro T hd M N C hs
  obtain ⟨f,_,hf⟩ := circuit_signal C hs
  exact hl _ hd _ f hf

theorem quadratic_cost (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      (⌈c * (Fintype.card T : ℝ)^2⌉₊ : ℕ∞) ≤ Q T ε := by
  obtain ⟨c,hc,d₀,hl⟩ := quadratic h₀ h₁
  refine ⟨c,hc,d₀,?_⟩
  intro T hd
  apply le_minimumCost_iff.mpr
  rintro _ ⟨M,N,rfl,C,hC⟩
  exact Nat.ceil_le.mpr (hl T hd C hC)

end QuantumSwitch.Paper.Lower.Sharp
