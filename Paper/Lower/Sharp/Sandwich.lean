import Paper.Lower.Sharp.Finite
import Paper.Lower.Sharp.Limit

/-!
# Fixed-rank-fraction bounds for the lower and upper limits of the signal

The schedule and the measured expectation do not depend on τ. The
dimension limit is taken before removing τ at each fixed pair (δ,η).
-/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

variable {d q : ℕ → ℕ} {f : ℕ → ℕ → ℝ → ℝ} {ε G C O δ η τ : ℝ}

def statistic (d : ℕ → ℕ) (f : ℕ → ℕ → ℝ → ℝ) (δ η : ℝ) (n : ℕ) : ℝ :=
  f n (fraction d δ n) η

theorem limits_at (h : Subquadratic d q) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hf : ∀ᶠ n in atTop, Sampled ε G C O (d n) (q n) (f n))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    let S := statistic d f δ η
    required ε η G δ ≤ liminf S atTop ∧ liminf S atTop ≤ limsup S atTop ∧
      limsup S atTop ≤ ceiling τ G O δ := by
  intro S
  have hr := fraction_large h.dim hδ
  have hrd := fraction_ratio h.dim hδ
  apply interval_limits (lower_limit ε η G hr hrd) (upper_limit h η τ G O hc hδ hr hrd)
  filter_upwards [admissible h he hc hη hη' hτ hτ' hδ hδ',hf] with n hn hs
  exact hs _ hn.1 hn.2.1 _ _ _ hn.2.2

theorem limits (h : Subquadratic d q) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hf : ∀ᶠ n in atTop, Sampled ε G C O (d n) (q n) (f n))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    let S := statistic d f δ η
    required ε η G δ ≤ liminf S atTop ∧ liminf S atTop ≤ limsup S atTop ∧
      limsup S atTop ≤ 2 * Haar.errorConst O * δ^2 := by
  intro S
  have hi : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      required ε η G δ ≤ liminf S atTop ∧ liminf S atTop ≤ limsup S atTop ∧
      limsup S atTop ≤ ceiling t G O δ := by
    intro t
    exact limits_at h he hc hf hδ hδ' hη hη'
  have h1 := hi zero_lt_one le_rfl
  refine ⟨h1.1,h1.2.1,?_⟩
  have ht : Continuous (fun t : ℝ => ceiling t G O δ) := by unfold ceiling; fun_prop
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), limsup S atTop ≤ ceiling t G O δ := by
    have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hu] with t h₀ h₁
    exact (hi h₀ h₁.le).2.2
  have hb := ge_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 0) (x := 0)) hl
  simpa only [ceiling,mul_zero,zero_mul,zero_add,mul_assoc] using hb

theorem lower_simplify (he : ε ≤ 1) (hg : 0 ≤ G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    1 - 2*ε - 4*η - (2+3*G)*δ ≤ required ε η G δ := by
  have h₀ : (1-η)^2 ≤ 1 := by nlinarith
  have h₁ : (1-η)^2 * δ^2 ≤ δ :=
    (mul_le_of_le_one_left (sq_nonneg _) h₀).trans (by nlinarith)
  have ha : 1-(1-η)^2+2*ε ≤ 3 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right ha (mul_nonneg hg hδ.le)
  unfold required
  linarith only [h₁,h₂,sq_nonneg η]

/-- Equation (quad-limit) with explicit absolute coefficients. -/
theorem quad_limit (h : Subquadratic d q) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hg : 0 ≤ G) (hc : 0 ≤ C) (hf : ∀ᶠ n in atTop, Sampled ε G C O (d n) (q n) (f n))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    let S := statistic d f δ η
    1 - 2*ε - 4*η - (2+3*G)*δ ≤ liminf S atTop ∧
      liminf S atTop ≤ limsup S atTop ∧ limsup S atTop ≤ 2 * Haar.errorConst O * δ^2 := by
  have hh := limits h he hc hf hδ hδ' hη hη'
  exact ⟨(lower_simplify he' hg hδ hδ' hη hη').trans hh.1,hh.2⟩

theorem eventually_subquadratic (hd : Tendsto d atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ) / (d n:ℝ)^2) atTop (𝓝 0)) :
    ∃ q', Subquadratic d q' ∧ q =ᶠ[atTop] q' := by
  let q' := fun n => min (q n) (d n ^ 2)
  have ha : q =ᶠ[atTop] q' := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),
      hq.eventually (eventually_lt_nhds zero_lt_one)] with n hn ht
    have hlt : (q n:ℝ) < (d n:ℝ)^2 := by
      simpa only [one_mul] using
        (div_lt_iff₀ (by positivity : 0 < (d n:ℝ)^2)).mp ht
    exact (min_eq_left (by exact_mod_cast hlt.le : q n ≤ d n ^ 2)).symm
  have h : Subquadratic d q' := by
    refine ⟨hd,fun _ => min_le_right _ _,hq.congr' ?_⟩
    filter_upwards [ha] with n hn
    rw [hn]
  exact ⟨q',h,ha⟩

/-- The budget assumption need only be asymptotic. Clipping finitely many
terms is confined to the proof and leaves the signal itself unchanged. -/
theorem signal_limits (hd : Tendsto d atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ) / (d n:ℝ)^2) atTop (𝓝 0))
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hg : 0 ≤ G) (hc : 0 ≤ C)
    (hf : ∀ n, Sampled ε G C O (d n) (q n) (f n))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    let S := statistic d f δ η
    1 - 2*ε - 4*η - (2+3*G)*δ ≤ liminf S atTop ∧
      liminf S atTop ≤ limsup S atTop ∧ limsup S atTop ≤ 2 * Haar.errorConst O * δ^2 := by
  obtain ⟨q',h,ha⟩ := eventually_subquadratic hd hq
  apply quad_limit (f := f) (C := C) h he he' hg hc _ hδ hδ' hη hη'
  filter_upwards [ha] with n hn
  rw [← hn]
  exact hf n

end QuantumSwitch.Paper.Lower.Sharp
