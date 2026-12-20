import Accuracy.Cut.NullBranches
import Accuracy.Blocks.Theorem

/-!
# The two-block bound with zero-probability exceptions

The budget is unchanged whether the prescribed order is imposed on all
syntax paths or only on the histories with nonzero probability for some
pair of channels and some state.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks

open Cut Cut.Prune

variable {T : Register} {M N : ℕ} {ε : ℝ}

def firstLabel (o : Order) : Slots M N → Bool :=
  match o with
  | .initial => label
  | .left => label
  | .right => other label

def adaptive (o : Order) : Bool :=
  match o with
  | .initial => true
  | .left => false
  | .right => false

theorem allowed_order (o : Order) (c : SwitchCircuit T M N) :
    Allowed o c ↔ Prune.order (firstLabel o) (adaptive o) c := by
  cases o <;> rfl

def Supported (o : Order) (c : SwitchCircuit T M N) : Prop :=
  ∀ (A B : Channel T T) (ρ : State T.controlled),
    Prune.mass c (firstLabel o) (adaptive o) (Sum.elim (fun _ => A) (fun _ => B)) ρ.matrix = 0

theorem supported_iff [Nonempty T] (o : Order) :
    (∃ c : SwitchCircuit T M N, Supported o c ∧ c.Simulates ε) ↔
      ∃ c : SwitchCircuit T M N, Allowed o c ∧ c.Simulates ε := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨d,hd,he⟩ := Prune.switch (firstLabel o) (adaptive o) c hc
    exact ⟨d,(allowed_order o d).mpr hd,fun A B => by rw [he]; exact h A B⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,fun _ _ _ => mass_of_order c _ _ ((allowed_order o c).mp hc) _ _,h⟩

theorem cost_supported [Nonempty T] (o : Order) :
    minimumCost (fun q => ∃ M N : ℕ, q = M + N ∧
      ∃ c : SwitchCircuit T M N, Supported o c ∧ c.Simulates ε) =
        cost o T ε := by
  unfold cost Feasible
  simp only [supported_iff]

theorem uniform_supported :
    ∃ b : ℝ, 0 < b ∧ ∀ (o : Order) (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ q : ℕ, minimumCost (fun q => ∃ M N : ℕ, q = M + N ∧
          ∃ c : SwitchCircuit T M N, Supported o c ∧ c.Simulates ε) = (q : ℕ∞) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (q : ℝ) ∧
          (q : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε := by
  obtain ⟨b,hb,h⟩ := uniform
  refine ⟨b,hb,fun o T _ hd ε hε he => ?_⟩
  rw [cost_supported]
  exact h o T hd ε hε he

end QuantumSwitch.Accuracy.Blocks
