import Accuracy.Lower.Past.Hit
import Accuracy.Lower.Past.Balanced
import Accuracy.Lower.FlagWindow.Support

/-!
# Deciding the charged first hits from the flags seen so far
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k n m : ℕ} {s : Fin n} (A : Positions n) (ω : I s → Flag)

def selection : Positions n := positions A replace (splice ω fun _ => idle)

def earlier : Positions n := (selection Aᶜ ω).filter (· < s)

def Valid (m : ℕ) : Prop := s ∈ selection A ω ∧ (earlier A ω).card ≤ m

instance (m : ℕ) : Decidable (Valid A ω m) := by unfold Valid; infer_instance

theorem selected_flag (h : s ∈ selection A ω) : ω (endAt s) = replace := by
  have he := (Finset.mem_filter.mp h).2
  simpa [splice,endAt] using he

theorem earlier_lt (i : Fin n) (hi : i ∈ earlier A ω) : i < s := (Finset.mem_filter.mp hi).2

abbrev TestSpace (k : ℕ) (s : Fin n) := Head k s ⊕ (Fin n × Head k s)

def observer (k m : ℕ) : (Head k s → ℂ) →ₗ[ℂ] (TestSpace k s → ℂ) :=
  if Valid A ω m then (clip (stage k s (earlier A ω))).comp (hit k s (selection A ω))
  else 0

def budget (u : Head k s → ℂ) : ℝ :=
  if s ∈ selection A ω then weight (hit k s (selection A ω) u) else 0

theorem budget_nonneg (u : Head k s → ℂ) : 0 ≤ budget A ω u := by
  unfold budget
  split
  · exact weight_nonneg _
  · exact le_rfl

theorem observer_bound (m : ℕ) (u : Head k s → ℂ) :
    weight (observer A ω k m u) ≤ budget A ω u := by
  rw [observer]
  split
  · rename_i h
    rw [budget,ite_eq_left h.1]
    exact clip_bound _ _
  · simpa [weight] using budget_nonneg A ω u

theorem observer_copies [NeZero k] (m : ℕ) (u : Head k s → ℂ) :
    weight (copies (observer A ω k m) u) ≤
    ((m : ℝ)/(k:ℝ)^2) * budget A ω u := by
  rw [observer,copies_weight]
  split
  · rename_i h
    rw [budget,ite_eq_left h.1]
    simp only [LinearMap.comp_apply,hit_unit h.1]
    exact (clip_uniform _ (fun i hi => (earlier_lt A ω i hi).le) _).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast h.2) (by positivity))
        (weight_nonneg _))
  · simp [weight]
    exact mul_nonneg (by positivity) (budget_nonneg _ _ _)

theorem observer_full [NeZero k] {r : ℕ} (G : Experiment k r n) (C : Protocol k n)
    (m : ℕ) (b : Bit) (S : Mask) :
    (∑ d : Address, ∑ t : Tail C s,
      (weight (observer A ω k m (slice C s ω t (piece (G.actual C) b S d))) -
        weight (copies (observer A ω k m) (slice C s ω t (piece (G.actual C) b S d))))) = 0 := by
  by_cases h : Valid A ω m
  · exact centered_energy _ G C ω (selected_flag A ω h.1) b S
  · simp [observer,h,copies,weight]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
