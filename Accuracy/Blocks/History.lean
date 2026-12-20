import Accuracy.Blocks.Emission

/-! # Private records of the selected initial run -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T J : Register} {I : Type} [Fintype I] [DecidableEq I]
  {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S} {c : Machine S T Ω}
  {D : Events T J} {s t : Fin 2} {ε p : ℝ}
  (V : ReferenceIsometry I T) (e : T) {K L : CMatrix I}

theorem emitted_weight (d : Routes a c J D) (ht : Kᴴ * K + Lᴴ * L = 1) :
    ∑ j, (hidden (emitted V e D s K L j)).trace.re = startMass a c V s := by
  simp only [emitted_hidden V e D s K L]
  exact d.weight V _ _ (channel_run V e K L ht) s

variable [Nonempty I]

theorem emitted_count (d : Routes a c J D) (ht : Kᴴ * K + Lᴴ * L = 1)
    (hp : 0 ≤ p) (hl : Lᴴ * L ≤ p • (1 : CMatrix I)) :
    ∑ j, (chosen D j).path.m * (hidden (emitted V e D s K L j)).trace.re ≤
      (num a Ω : ℝ) * p := by
  have hw := d.count _ _ (channel_run V e K L ht) p hp (trial_rare V e K L hp hl) (prepare V s)
  rw [← mass,prepare_mass,mul_one] at hw
  simp only [emitted_hidden V e D s K L]
  refine le_trans ?_ hw
  exact sub_le (fun j => (D j).picked)
    (fun j => (D j).path.m * (hidden ((D j).before (trial V e K L) (prepare V s))).trace.re)
    (fun j => mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _))

theorem emitted_decoupled (d : Routes a c J D) (h : Simulates a c s ε) (hne : s ≠ t)
    (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (ht : Kᴴ * K + Lᴴ * L = 1) :
    ∑ j, traceNorm (decouple (hidden (emitted V e D s K L j))) ≤ 20 * Real.sqrt ε := by
  simp only [emitted_hidden V e D s K L]
  refine le_trans ?_ (d.decoupled h hne hε h₁ V _ _ (channel_run V e K L ht))
  exact sub_le (fun j => (D j).picked)
    (fun j => traceNorm (decouple (localState V (trial V e K L) (D j) s)))
    (fun j => traceNorm_nonneg _)

theorem measurements (d : Routes a c J D) (hc : Consecutive a c)
    (h : Simulates a c s ε) (hne : s ≠ t) (he : Outside V e)
    (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8) (ht : Test p K L) :
    Measurements V (startMass a c V s) 20 ε p (num a Ω) K L (emitted V e D s K L) := by
  have hs : Kᴴ * K + Lᴴ * L = 1 := by rw [ht.complete,sub_add_cancel]
  have hk : 0 < (code K).trace.re := by linarith [code_trace_sum ht,(code_trace ht).2]
  refine ⟨emitted_weight V e d hs, ?_, emitted_decoupled V e d h hne hε h₁ hs, ?_, ?_⟩
  · exact (emitted_count V e d hs (by positivity) ht.upper).trans (le_of_eq (by ring))
  · have hw := emitted_test V e d hc h hs (good_off V)
    rw [off_ideal V e K L he] at hw
    linarith
  · have hw := emitted_test V e d hc h hs (good_gap V hk)
    rw [gap_ideal V e K L he hk,Matrix.trace_zero,Complex.zero_re] at hw
    linarith

theorem large_cut {e : T} (hn : 0 < num (other a) Ω) (hc : Consecutive a c)
    (h : Simulates a c s ε) (hne : s ≠ t) (he : Outside V e) (hk : 2 ≤ Fintype.card I)
    (hw : 1/3 ≤ startMass a c V s) (hε : 0 < ε) (h₁ : ε ≤ threshold 20) :
    rate 20 * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (num a Ω : ℝ) := by
  obtain ⟨J,D,d⟩ := exists_routes a c hn
  have hm := d.weight_le V _ _ (channel_run V e 1 0 (by simp)) s
  exact Cut.lower V (emitted V e D s) hk hw hm hε h₁
    (fun j => (Nat.le_add_left _ _).trans (d.length j))
    (emitted_poly V e D s) (fun _ hp hp' _ _ ht =>
      measurements V e d hc h hne he hε.le (h₁.trans (threshold_le_one _)) hp hp' ht)

end QuantumSwitch.Accuracy.Blocks
