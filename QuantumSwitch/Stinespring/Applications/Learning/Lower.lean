import QuantumSwitch.Stinespring.Applications.Learning.Provider
import QuantumSwitch.Stinespring.Applications.Learning.Dimension
import QuantumSwitch.Stinespring.Applications.Learning.Restriction

/-!
# Consequences of a quadratic lower bound for switch simulation

The argument uses one external premise, the switch lower bound at the
specified accuracy. The first conclusion is uniform over dyadic dimensions
and growing rank promises. The second applies even when the auxiliary
qubit is fixed to the identity, as needed for the recovery example.
-/

namespace QuantumSwitch.Learning

open QIT

noncomputable section

def Quadratic (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
    ∀ {M N} (C : SwitchCircuit T M N), C.Simulates ε →
      c * (Fintype.card T : ℝ) ^ 2 ≤ ((M+N : ℕ) : ℝ)

variable {ε : ℝ}

theorem rank_bound (hb : Quadratic ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ (T H E : Register) [Nonempty T] [Nonempty H]
      {k q : ℕ} (C : DilationCircuit (T.tensor H) E q), k₀ ≤ k →
      Fintype.card T ^ 2 ≤ k → k < 4 * Fintype.card T ^ 2 →
      RankPromised C k ε → c * k ≤ (q : ℝ) := by
  obtain ⟨c,hc,d₀,h⟩ := hb
  refine ⟨c / 8, by positivity, cutoff c d₀, ?_⟩
  intro T H E _ _ k q C hk hl hu hh
  obtain ⟨s,hs⟩ := promised_switch (T := T) (H := H) hh hl
  exact absorb_one hc hk hu.le (h T (above_cutoff hk hu.le) s hs)

/-- For every allowed pair d=2^n, k≤d², fix a factorization of the input
register independent of the channel, the circuit, and its environment. -/
theorem learning_bound (hb : Quadratic ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ {k n : ℕ}, 1 ≤ k → k₀ ≤ k → k ≤ (2 ^ n) ^ 2 →
      ∃ r ≤ n, Fintype.card ((block r).tensor (block (n-r))) = 2 ^ n ∧
        (2 ^ r) ^ 2 ≤ k ∧ k < 4 * (2 ^ r) ^ 2 ∧
        ∀ (E : Register) {q : ℕ} (C : DilationCircuit ((block r).tensor (block (n-r))) E q),
          RankPromised C k ε → c * k ≤ (q : ℝ) := by
  obtain ⟨c,hc,k₀,h⟩ := rank_bound hb
  refine ⟨c,hc,k₀,?_⟩
  intro k n hk hk' hd
  obtain ⟨r,hr,hl,hu⟩ := dyadic hk hd
  refine ⟨r,hr,total_size hr,hl,hu,?_⟩
  intro E q C ha
  have hn (j : ℕ) : Nonempty (block j) :=
    Fintype.card_pos_iff.mp (by rw [block_size]; positivity)
  let := hn r
  let := hn (n-r)
  exact h (block r) (block (n-r)) E C hk' (by rw [block_size]; exact hl)
    (by rw [block_size]; exact hu) ha

/-- Restriction to the qubit-identity subfamily already forces quadratic
cost in the full dimension d=2m. -/
theorem qubit_bound (hb : Quadratic ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T E : Register) [Nonempty T] {q : ℕ}
      (C : DilationCircuit (T.tensor (Register.dim 2)) E q),
      d₀ ≤ Fintype.card (T × Fin 2) →
      (∀ N : Channel T T, Supplies C (N.prod (Channel.idChannel (Fin 2))) ε) →
      c * (Fintype.card (T × Fin 2) : ℝ) ^ 2 ≤ (q : ℝ) := by
  obtain ⟨c,hc,d₀,h⟩ := hb
  refine ⟨c / 8, by positivity, cutoff c d₀, ?_⟩
  intro T E _ q C hd ha
  obtain ⟨s,hs⟩ := reduced_exists (T := T) (H := Register.dim 2) (c := C) ha
  have hk : cutoff c d₀ ≤ Fintype.card (T × Fin 2) ^ 2 :=
    hd.trans (Nat.le_self_pow (by decide) _)
  have hu : Fintype.card (T × Fin 2) ^ 2 ≤ 4 * Fintype.card T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_pow, mul_comm, show 2 ^ 2 = (4 : ℕ) by decide]
  simpa only [Nat.cast_pow] using absorb_one hc hk hu (h T (above_cutoff hk hu) s hs)

end

end QuantumSwitch.Learning
