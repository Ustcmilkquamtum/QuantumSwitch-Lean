import Accuracy.Blocks.Observed
import Accuracy.Blocks.Compare

/-! # Uniform lower bound on two consecutive blocks, including dimension two -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

theorem qubit (hd : Fintype.card T = 2) (hc : Consecutive label c)
    (h : c.Simulates ε) (hε : 0 < ε) (he : ε ≤ cutoff) :
    1/3600 ≤ ((M+N : ℕ) : ℝ) * Real.sqrt ε := by
  let g : Q ≃ T := (Fintype.equivFinOfCardEq hd).symm
  obtain ⟨a,s,t,hn,hn',hc',h',ht,hw⟩ := dominant (basis g) (g 0) hd.ge hc h hε he
  obtain ⟨J,D,d⟩ := exists_routes a c hn
  obtain ⟨hm,hN⟩ := query_counts hd.ge h (he.trans cutoff_le)
  exact compare_radii (observed_degree (s := s) g d hn')
    (transition_eq (observed g D s)) hw (by omega)
    (fun _ hz => observed_radial g d hn' hc' h' ht hε.le (by linarith [cutoff_le]) hz)

def lowerRate (b : ℝ) :=
  min (rate 20 / 4) (min (1/14400) (b * Real.sqrt cutoff))

theorem lowerRate_pos {b : ℝ} (hb : 0 < b) : 0 < lowerRate b := by
  have := rate_pos 20
  have := cutoff_pos
  unfold lowerRate
  positivity

theorem circuit :
    ∃ b : ℝ, 0 < b ∧ ∀ (T : Register), 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), Consecutive label c →
        c.Simulates ε → 0 < ε → ε ≤ 1/4 →
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ ((M+N : ℕ) : ℝ) := by
  obtain ⟨b,hb,hq⟩ := Cut.fixed
  refine ⟨lowerRate b,lowerRate_pos hb,?_⟩
  intro T hd M N ε c hc h hε he
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  by_cases hr : ε ≤ cutoff
  · by_cases hl : 3 ≤ Fintype.card T
    · exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hs.le)
        (large hl hc h hε hr)
    · have ht : Fintype.card T = 2 := by omega
      rw [div_le_iff₀ hs,ht,Nat.cast_ofNat]
      have hm : lowerRate b ≤ 1/14400 := (min_le_right _ _).trans (min_le_left _ _)
      exact le_trans (by linarith) (qubit ht hc h hε hr)
  · have ht := Real.sqrt_le_sqrt (le_of_not_ge hr)
    have hm : lowerRate b ≤ b * Real.sqrt cutoff :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hs]
    have hw := mul_le_mul (hq T hd c h he) ht (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (by linarith)

end QuantumSwitch.Accuracy.Blocks
