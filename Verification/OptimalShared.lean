import Verification.OptimalSharedInstruments
import Verification.OptimalSharedMoments
import Verification.OptimalSharedCalibration
import Accuracy.Optimal.Shared.ADiagonal
import Accuracy.Optimal.Shared.BLocalPrice
import Accuracy.Optimal.Shared.BackA
import Accuracy.Optimal.Shared.CoincidentPrice
import Accuracy.Optimal.Shared.GoodTail
import Accuracy.Optimal.Shared.InsertionPrice
import Accuracy.Optimal.Shared.OffRow
import Accuracy.Optimal.Shared.PairPrice
import Accuracy.Optimal.Precision.Segments

/-! # Shared results for the Draft 3 proof

The imported tests check the finite instrument, Gaussian moments, program
bounds, calibration and derivatives. This module checks their application
to the physical histories. Together the four files audit 75 named theorems.
-/

open Matrix QIT QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Shared Optimal.Moments Optimal.Precision
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

/- A single pair of sectors works for all changes of a physical box,
including all positions, frames, trials and operator bounds. -/
example : ∀ H : ℝ, 1 ≤ H → ∃ A : ℝ, 1 ≤ A ∧ ∃ k₀ : ℕ,
    ∀ {k K q R : ℕ} [NeZero k] [NeZero K], k₀ ≤ k → Real.sqrt k ≤ load q k →
      Fintype.card (Key K) * (6 * (R : ℝ)) ≤ H*k*load q k →
    ∀ (S : Setting k K q R) (C : Precision.Circuit k K (2*q)) (a : Tag K),
    ∀ (isA : Bool) (b : Bit), isA = true ∨ b = 1 →
    ∃ P Q : CMatrix (Tape k q), GoodTape b (A*k*load q k) P Q ∧
      ∀ (p : Trial K) (F : Frames k K) (r : Fin (2*q)) (M : Box k K) (d : ℝ),
        0 ≤ d → Bound d (Iso.expose M) →
        weight ((1 - S.takeTape C a isA P) *ᵥ
          (S.capture C a).emit p (atCall C (fills S.G S.O F) r M)) ≤
            A * d * Real.exp (-(k * load q k / A)) :=
  Shared.good_tail

section History

variable {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (c e : Bit) (t : Fin q)

/- The local bound tests every input in the past, with no restriction
on its private auxiliary systems. -/
example (v : Pair k → Pair k → S.Evidence C a → ℂ)
    (hv : ∀ l m, (S.law C a F).filtration.Past (atB t) (v l m)) :
    weight (((k:ℂ)⁻¹)^2 • ∑ l, ∑ m, S.atomB C a c e t l m *ᵥ v l m) ≤
      288 / (k:ℝ)^5 * S.columnBill C a t v :=
  BPrice.double S C a c e t F (BPrice.local_grid S C a e t F) v hv

example (v : Pair k → S.Evidence C a → ℂ)
    (hv : ∀ l, (S.law C a F).filtration.Past (atB t) (v l)) :
    weight ((k:ℂ)⁻¹ • ∑ l, S.defect C a F c e t l *ᵥ v l) ≤
      588 / (k:ℝ)^2 * S.atX C a t v :=
  Defect.defect_past S C a c e t F v hv

/- The reference estimate uses the full schedule. The X estimate applies
to an arbitrary subset of the schedule, including a nonconsecutive one. -/
example {H : ℝ} {P Q V W : CMatrix (Tape k q)}
    (h : S.Large) (hH : 1 ≤ H)
    (g : S.Sector C a true 0 H P Q) (g' : S.Sector C a false 1 H V W)
    (hX : S.BlockBell C a) (p : Trial K) (hc : c ≠ e) (I : Finset (Fin q)) :
    (∑ t, S.atRef C a t (S.insertedA C a F c e (S.state C a F p) Finset.univ t)) ≤
      Diagonal.rate K S.B H*q*(k*load q k)^2 ∧
    (∑ t ∈ I, S.atX C a t (S.insertedA C a F c e (S.state C a F p) I t)) ≤
      Diagonal.rate K S.B H*I.card*(k*load q k)*((k:ℝ)^2+I.card) := by
  have h' := Diagonal.prices S C a h hH g g' hX
  exact ⟨h'.ref p F c e hc,h'.block p F c e I hc⟩

end History

run_cmd do
  for n in [``Good.good_tape, ``Good.one_change, ``Shared.good_tail,
    ``BPrice.joint_bound, ``BPrice.local_grid, ``b_local_price, ``coincident_price,
    ``Defect.bright_weight, ``Defect.dark_weight, ``pair_price,
    ``Diagonal.base_budget, ``Diagonal.cap, ``Diagonal.probe_good, ``Shared.insertion_price,
    ``back_a_price, ``Setting.a_diagonal_cost, ``Setting.fullOff_rare,
    ``Setting.fullOff_energy, ``Precision.segments] do
    Verification.checkTheorem n
