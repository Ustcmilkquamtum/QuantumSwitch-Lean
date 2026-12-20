import Accuracy.Cut.Bell
import Accuracy.Cut.Twirl

/-!
# Corrected-unitary tests for a switch simulator

A single theorem covers both orders. It does not require consecutive
blocks, or even that the cut occur after a nonempty first run. Thus it
also supplies the private decoupling estimate for the one-query theorem.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score Circuit

variable {S : Type} [DecidableEq S] {T J : Register} {Ω : Finset S}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Machine (S : Type) [DecidableEq S] (T : Register) (Ω : Finset S) :=
  Circuit (homPorts S T) T.controlled T.controlled Ω

def process (a : S → Bool) (c : Machine S T Ω) (A B : Channel T T) :=
  c.channel fun s => if a s then A else B

theorem process_map (a : S → Bool) (c : Machine S T Ω) (A B : Channel T T) :
    (process a c A B).map = c.run (fill a A B) := by
  apply run_congr
  intro s _
  cases hs : a s <;> simp [fill,hs]

def Simulates (a : S → Bool) (c : Machine S T Ω) (s : Fin 2) (ε : ℝ) :=
  ∀ A B : Channel T T, CompleteBound (process a c A B) (directed s A B) ε

def unitChannel (U : Matrix.unitaryGroup T ℂ) : Channel T T :=
  Channel.ofReferenceIsometry ⟨U.val,unitary_left U⟩

abbrev Events (T J : Register) := J → Route T T.controlled T.controlled

variable {a : S → Bool} {c : Machine S T Ω} {s t : Fin 2} {ε : ℝ} {D : Events T J}

def localState (V : ReferenceIsometry I T) (F : Trial T I) (d : Route T T.controlled T.controlled)
    (s : Fin 2) := hidden (d.before F (prepare V s))

theorem Routes.control (d : Routes a c J D) (h : Simulates a c s ε) (ht : s ≠ t)
    (he : 0 ≤ ε) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) (U : Matrix.unitaryGroup I ℂ) :
    ∑ j, traceNorm (localState V F (D j) s - orbitRef (localState V F (D j) t) U) ≤
      8 * Real.sqrt ε + 2 * ε := by
  let W := liftU V (conjugate U)
  have hu := aligned ht A (unitChannel W) W rfl
  have hh := d.transfer F ha (h _ _) hu he (bell V) (bell_mass V)
  rw [sender_left, show (sender ht W).G * bell V = _ from sender_right V ht U] at hh
  simpa only [localState,Route.before,rotate_hidden] using hh

theorem Routes.identity_control (d : Routes a c J D) (h : Simulates a c s ε) (ht : s ≠ t)
    (he : 0 ≤ ε) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) :
    ∑ j, traceNorm (localState V F (D j) s - localState V F (D j) t) ≤
      8 * Real.sqrt ε + 2 * ε := by
  have hh := d.control h ht he V F A ha 1
  simpa only [orbitRef, OneMemClass.coe_one,Matrix.one_kronecker_one,
    Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] using hh

theorem Routes.averaged (d : Routes a c J D) (h : Simulates a c s ε) (ht : s ≠ t)
    (he : 0 ≤ ε) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) :
    ∑ j, traceNorm (localState V F (D j) s -
      mixed I ⊗ₖ partialTraceA (localState V F (D j) t)) ≤ 8 * Real.sqrt ε + 2 * ε :=
  block_twirl (fun j => localState V F (D j) s) (fun j => localState V F (D j) t)
    (d.control h ht he V F A ha)

theorem Routes.decoupled (d : Routes a c J D) (h : Simulates a c s ε) (ht : s ≠ t)
    (he : 0 ≤ ε) (h₁ : ε ≤ 1) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) :
    ∑ j, traceNorm (decouple (localState V F (D j) s)) ≤ 20 * Real.sqrt ε := by
  refine (block_decoupled (fun j => localState V F (D j) s)
    (fun j => localState V F (D j) t) (d.control h ht he V F A ha)).trans ?_
  linarith [Real.le_sqrt_of_sq_le (by nlinarith : ε^2 ≤ ε)]

end QuantumSwitch.Accuracy.Cut
