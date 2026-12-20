import QuantumSwitch.Circuits.Basic

/-! # Classical order sectors of a circuit
Summing first-query sectors recovers the full map. No order probabilities are
assumed independent of the circuit input.
-/

open QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

/-- Sum only the histories beginning with the named slot. -/
def runFirst {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (s : S) (A : Filling p) : MatrixMap X Y :=
  match c with
  | finish _ => 0
  | query t h R next => if t = s then (query t h R next).run A else 0
  | branch M next => ∑ i, ((next i).runFirst s A).comp (M.op i)

theorem runFirst_cp (c : Circuit p X Y Ω) (s : S) (A : Filling p)
    (h : ∀ t, MatrixMap.IsCompletelyPositive (A t)) :
    MatrixMap.IsCompletelyPositive (c.runFirst s A) := by
  have hz : ∀ P Q : Register, MatrixMap.IsCompletelyPositive (0 : MatrixMap P Q) := by
    intro P Q
    have e : MatrixMap.choi (0 : MatrixMap P Q) = 0 := rfl
    rw [MatrixMap.IsCompletelyPositive, e]
    exact Matrix.PosSemidef.zero
  induction c with
  | finish _ => exact hz _ _
  | query t ht R next ih =>
    rw [runFirst]
    split
    · exact run_cp _ A h
    · exact hz _ _
  | branch M next ih =>
    exact cp_sum _ (fun i => MatrixMap.isCompletelyPositive_comp _ _ (ih i) (M.cp i))

theorem sum_runFirst (c : Circuit p X Y Ω) (A : Filling p) (h : Ω.Nonempty) :
    ∑ s ∈ Ω, c.runFirst s A = c.run A := by
  induction c with
  | finish D => simp at h
  | query s hs R next ih =>
    simp [runFirst, Finset.sum_ite_eq]
  | branch M next ih =>
    rw [run]
    simp only [runFirst]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    simpa only [LinearMap.sum_apply] using LinearMap.congr_fun (ih i h) (M.op i ρ)

/-- The probability of choosing the first label cannot signal from the
channels, even though it can depend on the input. -/
theorem trace_runFirst (c : Circuit p X Y Ω) (s : S) (A B : Filling p)
    (ha : ∀ t, MatrixMap.IsTracePreserving (A t))
    (hb : ∀ t, MatrixMap.IsTracePreserving (B t)) (ρ : CMatrix X) :
    (c.runFirst s A ρ).trace = (c.runFirst s B ρ).trace := by
  induction c with
  | finish _ => rfl
  | query t ht R next ih =>
    rw [runFirst, runFirst]
    split
    · exact (run_tp _ A ha ρ).trans (run_tp _ B hb ρ).symm
    · rfl
  | branch M next ih =>
    rw [runFirst, runFirst, LinearMap.sum_apply, LinearMap.sum_apply, Matrix.trace_sum,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => ih i (M.op i ρ)

end QuantumSwitch.Circuit
