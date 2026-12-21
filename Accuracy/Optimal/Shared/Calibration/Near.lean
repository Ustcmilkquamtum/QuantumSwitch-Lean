import Accuracy.Optimal.Shared.Calibration.Notice

/-! # A deterministic decomposition near a probable set -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k n : ℕ} {M N : CMatrix (Pair k)} {r t r' t' b : ℝ}

def Parts (M : CMatrix (Pair k)) (r t : ℝ) : Prop :=
  ∃ G E, M = G + E ∧ CubeBound G r ∧ hs E ≤ t

theorem Parts.mono (h : Parts M r t) (hr : r ≤ r') (ht : t ≤ t') : Parts M r' t' := by
  obtain ⟨G,E,he,hg,hu⟩ := h
  exact ⟨G,E,he,hg.mono hr,hu.trans ht⟩

theorem Parts.op (h : ‖M‖ ≤ r) : Parts M r 0 :=
  ⟨M,0,(add_zero _).symm,CubeBound.op h,by simp [hs]⟩

theorem Parts.add (h : Parts M r t) (h' : Parts N r' t') : Parts (M+N) (r+r') (t+t') := by
  obtain ⟨G,E,rfl,hg,he⟩ := h
  obtain ⟨G',E',rfl,hg',he'⟩ := h'
  exact ⟨G+G',E+E',add_add_add_comm _ _ _ _,hg.add hg',
    (hs_triangle _ _).trans (add_le_add he he')⟩

theorem Parts.project (h : Parts M r t) {P Q : CMatrix (Fin k)}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (hf : (P ⊗ₖ Q)*M = M) :
    ∃ G E, M = G + E ∧ CubeBound G r ∧ hs E ≤ t ∧ (P ⊗ₖ Q)*E = E := by
  obtain ⟨G,E,he,hg,hu⟩ := h
  refine ⟨(P ⊗ₖ Q)*G,(P ⊗ₖ Q)*E,?_,hg.project hp hq,?_,?_⟩
  · rw [← Matrix.mul_add,← he,hf]
  · exact (hs_mul_left _ _).trans ((mul_le_of_le_one_left (hs_nonneg _)
      (projection_norm (proj_tensor hp hq))).trans hu)
  rw [← Matrix.mul_assoc,(proj_tensor hp hq).isIdempotentElem.eq]

variable [NeZero k] {Ω : Set (Orient (Pair k) n)}
  {f : Orient (Pair k) n → CMatrix (Pair k)}

def passing (Ω : Set (Orient (Pair k) n))
    (f : Orient (Pair k) n → CMatrix (Pair k)) (b : ℝ) :=
  {p | p ∈ Ω ∧ CubeBound (centerAt f p) (16*notice k n b)}

theorem measurable_passing (hΩ : MeasurableSet Ω) (hf : Continuous f) :
    MeasurableSet (passing Ω f b) := by
  have hx : IsClosed {p | CubeBound (centerAt f p) (16*notice k n b)} := by
    simp only [CubeBound,Set.ofPred_forall]
    repeat' (apply isClosed_iInter; intro)
    exact isClosed_le (((test _ _).continuous_of_finiteDimensional.comp
      (hf.sub continuous_const)).norm) continuous_const
  exact hΩ.inter hx.measurableSet

omit [NeZero k] in
theorem four_size {s : Finset (VecK k)} (hs : SphereNet 4 s) :
    ((four s).card:ℝ) ≤ Real.exp (72*k) := by
  have h : (s.card:ℝ) ≤ Real.exp (18*k) := by
    have ht : s.card ≤ 9^(2*k) := by simpa using hs.size
    refine (show (s.card:ℝ) ≤ 9^(2*k) by exact_mod_cast ht).trans
      ((pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 9] :
        9 ≤ Real.exp 9) _).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [four,Finset.card_product,Nat.cast_mul]
  refine (mul_le_mul h (mul_le_mul h (mul_le_mul h h (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

omit [NeZero k] in
theorem quarter_exp (hk : 1 ≤ k) :
    24 * Real.exp (-949*k) ≤ 1/4 ∧ Real.exp (-1024*k) ≤ 1/4 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [neg_mul,neg_mul,Real.exp_neg,Real.exp_neg,mul_inv_le_iff₀ (by positivity),
    inv_le_iff_one_le_mul₀ (by positivity)]
  constructor
  · linarith [Real.add_one_le_exp (949*k)]
  linarith [Real.add_one_le_exp (1024*k)]

theorem probable_pass (hΩ : MeasurableSet Ω)
    (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k)) (hf : Continuous f)
    (hc : Control Ω f b) (hb : 0 < b) (hu : ∀ p, ‖f p‖ ≤ k^2*b) :
    1/2 ≤ (draws (Pair k) n).real (passing Ω f b) := by
  let μ := draws (Pair k) n
  obtain ⟨s,hs⟩ := sphere_net (Fin k) (by decide : 0 < 4)
  let bad (x : Four k) := {p | p ∈ Ω ∧ 4*notice k n b ≤ ‖coeff x (centerAt f p)‖}
  have hh : μ.real (Ω \ passing Ω f b) ≤ 24*Real.exp (-949*k) := by
    refine (union_bound bad ?_ (fun x hx => link_tail hΩ hw hf hc hb hu hs hx)).trans ?_
    · rintro p hp ⟨hp',hn⟩
      apply hn
      refine ⟨hp',?_⟩
      rw [show 16 * notice k n b = 4*(4*notice k n b) by ring]
      exact four_test hs (mul_nonneg (by norm_num) (notice_pos hb).le)
        fun x hx => le_of_not_ge fun hz => hp x hx ⟨hp',hz⟩
    refine (mul_le_mul_of_nonneg_right (four_size hs) (by positivity :
      0 ≤ 24*Real.exp (-1021*k))).trans_eq ?_
    rw [← mul_assoc,mul_comm _ (24:ℝ),mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hi : 1 ≤ μ.real (passing Ω f b) + (μ.real Ωᶜ + μ.real (Ω \ passing Ω f b)) := by
    rw [← probReal_univ (μ:=μ)]
    refine (measureReal_mono (show Set.univ ⊆
      passing Ω f b ∪ (Ωᶜ ∪ Ω \ passing Ω f b) by grind)).trans ?_
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  have hq := quarter_exp (k:=k) NeZero.one_le
  change 1/2 ≤ μ.real (passing Ω f b)
  linarith [hw.trans hq.2,hh.trans hq.1]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
