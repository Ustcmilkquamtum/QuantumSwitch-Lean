import Accuracy.Allocation.Types
import Paper.Exact.Mixture

/-!
# Single-slot experiments for the query allocation bound

The cut uses a query name. Histories need not visit that name at the
same time. The equality in Realizes uses arbitrary, possibly incomplete,
families of operators at that slot.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H : History} {T : Register}
    {M N : ℕ}

def onlyB {M N : ℕ} {T : Register} (t : Fin N) (A B : MatrixMap T T) :
    (Slots M N → MatrixMap T T) :=
  Sum.elim (fun _ => A) (fun i => if i = t then B else (Channel.idChannel T).map)

def selected (c : SwitchCircuit T M N) (A B : MatrixMap T T) : MatrixMap T.controlled T.controlled :=
  ∑ t : Fin N, c.run (onlyB (T := T) t A B)

def mixture (hN : 0 < N) (D : Channel T T) : Channel T T :=
  Paper.Exact.mix (Channel.idChannel T) D (1/(N:ℝ))
    ⟨by positivity, by
      have h : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
      rw [div_le_iff₀ (by positivity),one_mul]
      exact h⟩

def Realizes (c : SwitchCircuit T M N) (A : Channel T T) (Q : SlotsMap I T H) : Prop :=
  ∀ {U : Type} [Fintype U] (K : U → CMatrix T) (ρ : CMatrix T.controlled),
    ∑ j : H.J, ∑ w : H.P I j, ∑ l : U, Q j w (K l) * ρ * (Q j w (K l))ᴴ =
      selected c A.map (MatrixMap.ofKraus K) ρ

def PositiveSelection (c : SwitchCircuit T M N) (A : Channel T T) (hN : 0 < N) : Prop :=
  ∀ (D : Channel T T) (B : MatrixMap T T), MatrixMap.IsCompletelyPositive B →
    MatrixMap.IsCompletelyPositive (D.map - B) →
    MatrixMap.IsCompletelyPositive ((4*(N:ℂ)) • (c.output A (mixture (T := T) hN D)).map -
      selected c A.map B)

theorem selected_trace (c : SwitchCircuit T M N) (A B : MatrixMap T T)
    (ha : MatrixMap.IsTracePreserving A) (hb : MatrixMap.IsTracePreserving B)
    (ρ : CMatrix T.controlled) : (selected c A B ρ).trace = (N:ℂ) * ρ.trace := by
  have h (t : Fin N) (s : Slots M N) :
      MatrixMap.IsTracePreserving (onlyB (T := T) t A B s) := by
    obtain s|s := s
    · exact ha
    · simp only [onlyB, Sum.elim_inr]
      split
      · exact hb
      · exact (Channel.idChannel T).tracePreserving
  rw [selected, LinearMap.sum_apply, Matrix.trace_sum]
  simp [c.run_tp _ (h _) ρ]

end QuantumSwitch.Accuracy.Allocation.Physical
