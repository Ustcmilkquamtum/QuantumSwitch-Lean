import Paper.Lower.Sharp.Joint
import Paper.Lower.Sharp.Sandwich

/-!
# Vanishing of the differentiated interference at fixed rank fraction

The approximation of the measured signal is proved in absolute value.
The derivative overlap vanishes before either δ or η tends to zero.
-/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

variable {d q r : ℕ → ℕ} {f g : ℕ → ℕ → ℝ → ℝ} {G C O δ η : ℝ}

theorem meanCost_limit (h : Subquadratic d q) (G O : ℝ) (ht : 0 < δ)
    (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => meanCost G O (d n) (r n) (q n)) atTop
      (𝓝 (2 * Haar.errorConst O * δ^2)) := by
  have hg := gram_limit G hr hrd
  have hm := h.defect_limit O ht hrd
  have hk := rate_zero h ht hrd
  have hx := ((hk.const_mul 4).mul (hg.add hm)).add (hm.const_mul 2)
  have hy := hx.add ((hk.const_mul 2).mul_const O)
  simpa only [meanCost,mul_zero,zero_mul,add_zero,zero_add,mul_assoc] using hy

theorem temporalCost_limit (h : Subquadratic d q) (η τ G O : ℝ) (hc : 0 ≤ C)
    (ht : 0 < δ) (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => temporalCost η τ G C O (d n) (r n) (q n) (window C (d n) (r n) (q n)))
      atTop (𝓝 (64 * τ * (1+G*δ+Haar.errorConst O*δ^2))) := by
  have hg := gram_limit G hr hrd
  have hm := h.defect_limit O ht hrd
  have hv := h.reverse_zero η
  have hn := tail_zero h hc ht hrd
  have hw := window_ratio h hc ht hrd
  have hx := ((hw.add_const τ).const_mul 64).mul (hg.add hm)
  have hz := (hx.add (hv.const_mul (32*τ⁻¹))).add hn
  simpa only [temporalCost,zero_add,add_zero,mul_zero] using hz

theorem joint_limits (hd : Tendsto d atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ) / (d n:ℝ)^2) atTop (𝓝 0)) (hc : 0 ≤ C)
    (hf : ∀ n r, 1000 ≤ r → r ≤ d n → Joint G C O (d n) (q n) r (f n r) (g n r))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) :
    let S := statistic d f δ η
    let W := statistic d g δ η
    Tendsto W atTop (𝓝 0) ∧
    limsup (fun n => |S n - W n|) atTop ≤ 2 * Haar.errorConst O * δ^2 ∧
    limsup (fun n => |S n|) atTop ≤ 2 * Haar.errorConst O * δ^2 := by
  intro S W
  let r := fraction d δ
  have hr := fraction_large hd hδ
  have hrd := fraction_ratio hd hδ
  obtain ⟨q',h,ha⟩ := eventually_subquadratic hd hq
  let D := fun n => meanCost G O (d n) (r n) (q' n)
  let U := fun τ n => temporalCost η τ G C O (d n) (r n) (q' n) (window C (d n) (r n) (q' n))
  have hh (τ : ℝ) (ht : 0 < τ) (ht' : τ ≤ 1) :
      ∀ᶠ n in atTop, |S n - W n| ≤ D n ∧ |W n| ≤ U τ n := by
    filter_upwards [ha,admissible h (le_refl (0:ℝ)) hc hη hη' ht ht' hδ hδ'] with n hn hw
    have hx := hf n _ hw.1 hw.2.1
    rw [hn] at hx
    exact hx _ _ _ hw.2.2
  have hw : Tendsto W atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let b := fun τ : ℝ => 64 * τ * (1+G*δ+Haar.errorConst O*δ^2)
    have hb : Continuous b := by unfold b; fun_prop
    have he : ∀ᶠ τ in 𝓝[>] (0:ℝ), b τ < ε :=
      (hb.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (eventually_lt_nhds (by simpa only [b,mul_zero,zero_mul] using hε))
    have hu : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨τ,ht,hu',he'⟩ := ((show ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ from
      self_mem_nhdsWithin).and (hu.and he)).exists
    have hu'' : Tendsto (U τ) atTop (𝓝 (b τ)) := temporalCost_limit h η τ G O hc hδ hr hrd
    filter_upwards [hh τ ht hu'.le,hu''.eventually (eventually_lt_nhds he')] with n hn hl
    rw [Real.dist_eq,sub_zero]
    exact hn.2.trans_lt hl
  have hd' : Tendsto D atTop (𝓝 (2*Haar.errorConst O*δ^2)) :=
    meanCost_limit h G O hδ hr hrd
  refine ⟨hw,?_,?_⟩
  · apply (interval_limits (a := fun _ => (0:ℝ)) tendsto_const_nhds hd' ?_).2.2
    filter_upwards [hh 1 zero_lt_one le_rfl] with n hn
    exact ⟨abs_nonneg _,hn.1⟩
  · have ha' := hd'.add hw.abs
    rw [abs_zero,add_zero] at ha'
    apply (interval_limits (a := fun _ => (0:ℝ)) tendsto_const_nhds ha' ?_).2.2
    filter_upwards [hh 1 zero_lt_one le_rfl] with n hn
    refine ⟨abs_nonneg _,?_⟩
    rw [← sub_add_cancel (S n) (W n)]
    exact (abs_add_le _ _).trans (add_le_add hn.1 le_rfl)

/-- A uniform family of physical and differentiated statistics.
The conclusion holds for arbitrary circuits, including biased simulators. -/
theorem physical_interference {T : ℕ → Register} {M N : ℕ → ℕ}
    (hd : Tendsto (fun n => Fintype.card (T n)) atTop atTop)
    (hq : Tendsto (fun n => ((M n + N n : ℕ) : ℝ) / (Fintype.card (T n) : ℝ)^2) atTop (𝓝 0))
    (c : ∀ n, SwitchCircuit (T n) (M n) (N n)) :
    ∃ f g : ℕ → ℕ → ℝ → ℝ,
      (∀ n r, 1000 ≤ r → r ≤ Fintype.card (T n) → FromJoint (c n) r (f n r) (g n r)) ∧
      ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        let S := statistic (fun n => Fintype.card (T n)) f δ η
        let W := statistic (fun n => Fintype.card (T n)) g δ η
        Tendsto W atTop (𝓝 0) ∧
        limsup (fun n => |S n - W n|) atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 ∧
        limsup (fun n => |S n|) atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 := by
  choose f g hj using fun n r => circuit_joint (c n) r
  refine ⟨f,g,fun n r hr hd => (hj n r hr hd).1,?_⟩
  intro δ η hδ hδ' hη hη'
  exact joint_limits hd hq (by norm_num : (0:ℝ) ≤ 65536)
    (fun n r hr hd => (hj n r hr hd).2) hδ hδ' hη hη'

end QuantumSwitch.Paper.Lower.Sharp
