import Accuracy.Lower.Rare.Fits
import Accuracy.Lower.Past.Reverse

/-!
# The fourth-power obstruction in the intermediate query range

The same fixed schedule is used at every isometry and on both controls.
The reverse-time estimate is applied before selecting the output bits.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Filter

variable {k r m j n q : ℕ} {ε : ℝ}

theorem finite_interference [NeZero k] [NeZero r] {S : Choice} (h : S.Rounded k r m j)
    {C : Protocol k n} {D : Positions n} (hs : Simulates C D ε)
    (hε : 0 ≤ ε) (P : Probability) (he : ε ≤ P.p^4) (hn : 16*n*P.p ≤ m) :
    Balance k n r m j P noise tau ε := by
  let N : Noise k r := ⟨noise,Fin.castLEEmb h.r_le⟩
  let ι : ColumnMap k r := ⟨fun x => (x,0),fun _ _ h => congrArg Prod.fst h⟩
  have hp : P.p*n ≤ m := by nlinarith only [hn,mul_nonneg P.nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine integrated C D P N ι hs hε he tau_pos h.r_ge h.r_le h.m_pos hn h.j_ratio
    tau_pos tau_le h.width ?_
  intro X b
  exact Past.reverse (sample D P N ι X) C b hs hε he hp h.m_le

theorem budget {S : Choice} (hk : S.Large k) (hlo : k^2 ≤ q) (hhi : q ≤ k^4)
    {C : Protocol k (2*q)} {D : Positions (2*q)} (hs : Simulates C D ε) (hε : 0 ≤ ε) :
    slack^2 * S.γ^4 * (k:ℝ)^8 ≤ (q:ℝ)^4 * ε := by
  obtain ⟨r,m,j,h⟩ := S.round hk
  have hk' : 0 < k := h.k_pos
  have hr' : 0 < r := by have := h.r_ge; omega
  have : NeZero k := ⟨hk'.ne'⟩
  have : NeZero r := ⟨hr'.ne'⟩
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by positivity) hlo)
  have hγ := S.hg
  have hl : (k:ℝ)^2 ≤ q := by exact_mod_cast hlo
  have hu : (q:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast hhi
  let P : Probability := ⟨S.γ * (k:ℝ)^2 / q,by positivity,by
    rw [div_le_iff₀ hq,one_mul]
    exact (mul_le_of_le_one_left (sq_nonneg _) (S.hg'.trans slack_le)).trans hl⟩
  have hp : 0 < P.p := by change 0 < S.γ * (k:ℝ)^2 / q; positivity
  have hpq : P.p*q = S.γ * (k:ℝ)^2 := div_mul_cancel₀ _ hq.ne'
  have hn : 16*((2*q:ℕ):ℝ)*P.p ≤ m := by
    push_cast
    linarith only [hpq,h.mlo]
  have hp' : S.γ ≤ P.p*k^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
    calc
      _ = P.p*q := hpq.symm
      _ ≤ P.p*(k:ℝ)^4 := mul_le_mul_of_nonneg_left hu hp.le
      _ = _ := by ring
  have ht := h.all_tails (n := 2*q) (by push_cast; linarith only [hu]) hp'
  have he : slack^2 * P.p^4 ≤ ε := by
    by_contra! he
    have he' : ε ≤ P.p^4 := he.le.trans (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ slack_pos.le slack_le))
    exact no_balance S hp he.le h.r_ratio h.degree ht h.m_ratio
      (finite_interference h hs hε P he' hn)
  calc
    _ = slack^2 * (P.p*q)^4 := by rw [hpq]; ring
    _ = (q:ℝ)^4 * (slack^2 * P.p^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem medium_budget :
    ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ {k q : ℕ}, K ≤ k → k^2 ≤ q → q ≤ k^4 →
        ∀ {ε : ℝ} {C : Protocol k (2*q)} {D : Positions (2*q)}, Simulates C D ε → 0 ≤ ε →
          a * (k:ℝ)^8 ≤ (q:ℝ)^4 * ε := by
  obtain ⟨S⟩ := choice_exists
  obtain ⟨K,hK⟩ := eventually_atTop.1 S.eventually_large
  have hg := S.hg
  have hu := slack_pos
  refine ⟨slack^2 * S.γ^4,by positivity,max 1 K,le_max_left _ _,?_⟩
  intro k q hk h₀ h₁ ε C D h hε
  exact budget (hK k ((le_max_right _ _).trans hk)) h₀ h₁ h hε

end QuantumSwitch.Accuracy.Lower.Rare
