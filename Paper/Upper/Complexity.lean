import Paper.Upper.Program
import QIT.States.TraceNorm.Variational

/-! # Uniform query bounds, including tolerances greater than one -/

open QIT Real
noncomputable section
namespace QuantumSwitch.Paper.Upper

variable {T : Register} {ε : ℝ}

theorem distance_le_one {α : Type} [Fintype α] [DecidableEq α] (ρ σ : State α) :
    ρ.normalizedTraceDistance σ ≤ 1 := by
  have ht := traceNorm_add_le ρ.matrix (-σ.matrix)
  rw [traceNorm_neg, traceNorm_posSemidef_eq_trace_re ρ.matrix ρ.pos,
    traceNorm_posSemidef_eq_trace_re σ.matrix σ.pos, ρ.trace_eq_one, σ.trace_eq_one,
    Complex.one_re] at ht
  change (1/2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ 1
  rw [sub_eq_add_neg]
  linarith

theorem no_calls (T : Register) (h : 1 ≤ ε) : SwitchFeasible T ε 0 := by
  have he : (∅ : Finset (Slots 0 0)) = Finset.univ := by
    ext s
    rcases s with i|i <;> exact Fin.elim0 i
  let c : SwitchCircuit T 0 0 :=
    (Circuit.finish (p := Circuit.homPorts (Slots 0 0) T) (X := T.controlled)
      (Y := T.controlled) (Channel.idChannel T.controlled)).castSlots he
  refine ⟨0,0,rfl,c,?_⟩
  intro A B S _ _ ρ
  exact (distance_le_one _ _).trans h

theorem query_arithmetic {d : ℕ} (hd : 0 < d) (hε : 0 < ε) (he : ε ≤ 1) :
    ((queries d ε + 1 : ℕ) : ℝ) ≤ (8 * π^2 + 3) * (d : ℝ)^2 / ε := by
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * π^2 * (d : ℝ)^2 / ε)
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have h₂ : 1 ≤ (d : ℝ)^2 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  unfold queries
  push_cast
  simp only [div_eq_mul_inv] at ht h₂ ⊢
  linarith only [ht, h₂]

theorem switch_all (T : Register) [Nonempty T] (hε : 0 < ε) :
    ∃ q, SwitchFeasible T ε q ∧
      (q : ℝ) ≤ (8 * π^2 + 3) * (Fintype.card T : ℝ)^2 / ε := by
  rcases le_total ε 1 with he|he
  · obtain ⟨M,hM,c,hc⟩ := one_query T hε
    exact ⟨_,⟨M,1,hM,c,hc⟩,query_arithmetic Fintype.card_pos hε he⟩
  · exact ⟨0,no_calls T he,by push_cast; positivity⟩

/-- The upper bound of Letter Theorem 2, with an absolute constant. -/
theorem uniform : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ q : ℕ, SwitchFeasible (.dim d) ε q ∧ (q : ℝ) ≤ C * (d : ℝ)^2 / ε := by
  refine ⟨8 * π^2 + 3,by positivity,?_⟩
  intro d hd ε hε
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hc : Fintype.card (Register.dim d) = d := Fintype.card_fin d
  have h := switch_all (.dim d) hε
  rw [hc] at h
  exact h

end QuantumSwitch.Paper.Upper
