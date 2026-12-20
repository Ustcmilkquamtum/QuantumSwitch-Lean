import QuantumSwitch.Stinespring.Applications
import Paper.Lower.Quadratic
import Paper.Applications.Weak

/-!
# S4.A and S4.B. Query costs for learning and error correction

The lower bounds here use the proved switch obstruction. The hidden law
can vary with the unknown channel and need only exist on the promised family.
-/

namespace QuantumSwitch.Paper

open QIT Learning

noncomputable section

variable {ε : ℝ}

/-- The factor of size m is arbitrary as long as m² ≤ k < 4m². -/
theorem rank_promise (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ (T H E : Register) [Nonempty T] [Nonempty H]
      {k q : ℕ} (C : DilationCircuit (T.tensor H) E q), k₀ ≤ k →
      Fintype.card T ^ 2 ≤ k → k < 4 * Fintype.card T ^ 2 →
      RankPromised C k ε → c * k ≤ (q : ℝ) :=
  rank_bound (Lower.quadratic h₀ h₁)

/-- The dyadic embedding realizes such a factor for each admissible pair. -/
theorem learning (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ {k n : ℕ}, 1 ≤ k → k₀ ≤ k → k ≤ (2 ^ n) ^ 2 →
      ∃ r ≤ n, Fintype.card ((block r).tensor (block (n-r))) = 2 ^ n ∧
        (2 ^ r) ^ 2 ≤ k ∧ k < 4 * (2 ^ r) ^ 2 ∧
        ∀ (E : Register) {q : ℕ} (C : DilationCircuit ((block r).tensor (block (n-r))) E q),
          RankPromised C k ε → c * k ≤ (q : ℝ) :=
  learning_bound (Lower.quadratic h₀ h₁)

/-- At the full rank bound no tensor factorization is needed. -/
theorem full_rank (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T E : Register) [Nonempty T] {q : ℕ}
      (C : DilationCircuit T E q), d₀ ≤ Fintype.card T →
      RankPromised C (Fintype.card T ^ 2) ε →
      c * (Fintype.card T : ℝ) ^ 2 ≤ (q : ℝ) := by
  obtain ⟨c,hc,d₀,h⟩ := Lower.quadratic h₀ h₁
  refine ⟨c / 8, by positivity, cutoff c d₀, ?_⟩
  intro T E _ q C hd ha
  let φ := basisVector (T := T) (Classical.arbitrary T)
  have hs : SwitchCircuit.Simulates (DilationCircuit.toSwitch C φ) ε :=
    fun A B => (ha A (rank_le A)).switch φ B
  have hk : cutoff c d₀ ≤ Fintype.card T ^ 2 :=
    hd.trans (Nat.le_self_pow (by decide) _)
  have hu : Fintype.card T ^ 2 ≤ 4 * Fintype.card T ^ 2 := by omega
  simpa only [Nat.cast_pow] using absorb_one hc hk hu (h T (above_cutoff hk hu) _ hs)

/-- Even the identity choice on the qubit forces quadratic access cost. -/
theorem petz_access (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T E : Register) [Nonempty T] {q : ℕ}
      (C : DilationCircuit (T.tensor (Register.dim 2)) E q),
      d₀ ≤ Fintype.card (T × Fin 2) →
      (∀ N : Channel T T, Supplies C (N.prod (Channel.idChannel (Fin 2))) ε) →
      c * (Fintype.card (T × Fin 2) : ℝ) ^ 2 ≤ (q : ℝ) :=
  qubit_bound (Lower.quadratic h₀ h₁)


/-- S4.A in an arbitrary choice of basis labels. The promise explicitly
counts Kraus operators and does not specify a representation to the circuit. -/
theorem learning_queries (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ {n k : ℕ}, 1 ≤ k → k₀ ≤ k → k ≤ (2^n)^2 →
      ∀ (T E : Register), Fintype.card T = 2^n →
        ∀ {q : ℕ} (C : DilationCircuit T E q),
          (∀ A : Channel T T, HasKraus A k → Supplies C A ε) → c * k ≤ (q : ℝ) := by
  obtain ⟨c,hc,d₀,h⟩ := Lower.quadratic h₀ h₁
  refine ⟨c/8,by positivity,cutoff c d₀,?_⟩
  intro n k hk hk' hd T E hT q C hC
  obtain ⟨r,hr,hl,hu⟩ := dyadic hk hd
  let e := Fintype.equivOfCardEq ((total_size hr).trans hT.symm)
  have hn (j : ℕ) : Nonempty (block j) :=
    Fintype.card_pos_iff.mp (by rw [block_size]; positivity)
  let := hn r
  let := hn (n-r)
  have : Nonempty T := Fintype.card_pos_iff.mp (by rw [hT]; positivity)
  rw [← block_size r] at hl hu
  obtain ⟨S,hS⟩ := arbitrary_switch (T := block r) (H := block (n-r)) e
    ((promise_iff C ε).mpr hC) hl
  exact absorb_one hc hk' hu.le (h _ (above_cutoff hk' hu.le) S hS)

/-- S4.B. The same family has one-query support recovery and quadratic
worst-case cost for two common dilation calls. -/
theorem petz_separation (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register) (x : T),
      (∀ N : Channel T T, Petz.Implements x N (Petz.one (Fin 2) x)) ∧
      (∀ N : Channel T T, ∀ C : Circuit (Petz.Oracle T (Fin 2))
        (Petz.Wire T (Fin 2)) (Petz.Wire T (Fin 2)) ∅, ¬ Petz.Implements x N C) ∧
      ∀ (E : Register) {q : ℕ} (C : DilationCircuit (T.tensor (Register.dim 2)) E q),
        d₀ ≤ Fintype.card (T × Fin 2) →
        (∀ (N : Channel T T) (U : ReferenceIsometry (Fin 2) (Fin 2)), U.matrix.IsHermitian →
          Supplies C (N.prod (Learning.unitary U)) ε) →
        c * (Fintype.card (T × Fin 2) : ℝ)^2 ≤ (q : ℝ) := by
  obtain ⟨c,hc,d₀,h⟩ := petz_access h₀ h₁
  refine ⟨c,hc,d₀,?_⟩
  intro T x
  have : Nonempty T := ⟨x⟩
  refine ⟨(Petz.exactly_one x).1,(Petz.exactly_one x).2,?_⟩
  intro E q C hd hC
  apply h T E C hd
  intro N
  rw [← identity_factor]
  exact hC N _ (Petz.involution _ (fun _ => rfl))

end

end QuantumSwitch.Paper
