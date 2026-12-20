import Accuracy.Lower.QubitBound
import Paper.Lower.Quadratic

/-!
# Uniform cost estimates away from the large-code, small-error regime

The constant-error quadratic estimate is extended to the finite set of
small dimensions by the omission test. For arbitrary register types the
qubit argument is pulled back along a two-dimensional basis embedding.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open QIT

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

theorem query_counts (hd : 2 ≤ Fintype.card T) (h : c.Simulates ε) (he : ε ≤ 1/4) :
    0 < M ∧ 0 < N := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card T by simpa using hd)
  exact Paper.Exact.both_queries h (by linarith) (g.injective.ne (by decide : (0 : Fin 2) ≠ 1))

theorem mixed (hd : 2 ≤ Fintype.card T) (h : c.Simulates ε) (h₀ : 0 ≤ ε) (he : ε ≤ 1/4) :
    Lower.qubitConstant ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2) ≤ Fintype.card T by simpa using hd)
  have ht := Paper.Exact.restrictTarget_simulates (a := .dim 2) (b := T)
    (ReferenceIsometry.ofInjective g g.injective) (QIT.Classical.basisState (0 : Fin 2)) h
  exact Lower.qubit_lower ht h₀ (by linarith)

def mixedRate := Real.sqrt (Lower.qubitConstant / 2)

theorem mixedRate_pos : 0 < mixedRate := by
  unfold mixedRate
  have := Lower.qubitConstant_pos
  positivity

theorem mixed_product (hd : 2 ≤ Fintype.card T) (h : c.Simulates ε) (h₀ : 0 ≤ ε)
    (he : ε ≤ 1/4) :
    mixedRate ≤ (M : ℝ) * N * Real.sqrt ε := by
  have hq := mixed hd h h₀ he
  obtain ⟨hm, hn⟩ := query_counts hd h he
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hs : (M : ℝ) + N ≤ 2 * (M : ℝ) * N := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg M) hn',
      le_mul_of_one_le_left (Nat.cast_nonneg N) hm']
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (M : ℝ)*N)) h₀
  rw [mixedRate,Real.sqrt_le_iff]
  exact ⟨by positivity, by rw [mul_pow,Real.sq_sqrt h₀]; linarith⟩

theorem fixed :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → ε ≤ 1/4 →
        b * (Fintype.card T : ℝ)^2 ≤ ((M + N : ℕ) : ℝ) := by
  obtain ⟨a,ha,d₀,hq⟩ := Paper.Lower.quadratic (ε := 1/4) (by norm_num) (by norm_num)
  let b : ℝ := (((d₀ : ℝ) + 1)^2)⁻¹
  have hb : 0 < b := by unfold b; positivity
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro T hd M N ε c h he
  by_cases hd' : d₀ ≤ Fintype.card T
  · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)).trans
      (hq T hd' c (h.mono he))
  · obtain ⟨hm,hn⟩ := query_counts hd h he
    have hw : (Fintype.card T : ℝ) ≤ (d₀ : ℝ)+1 := by
      exact_mod_cast (show Fintype.card T ≤ d₀+1 by omega)
    have hu : 1 ≤ ((M + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M+N by omega)
    refine (mul_le_mul (min_le_right a b) (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2)
      (by positivity) hb.le).trans ?_
    unfold b
    rwa [inv_mul_cancel₀ (by positivity : ((d₀:ℝ)+1)^2 ≠ 0)]

end QuantumSwitch.Accuracy.Cut
