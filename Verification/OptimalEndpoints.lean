import Accuracy.Optimal.Precision.Uniform
import Accuracy.Optimal.Precision.TailResult
import Verification.Audit

/-! # Boundary terms, link correction and the strict earlier derivative -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Moments Optimal.Precision
open Transcript World PhysicalPlan
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

example {K : ℕ} [NeZero K] {B : ℝ} (hB : 1 ≤ B) :
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q R), S.B = B →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (P Q : CMatrix (Tape k q)), S.Sector C a true 1 H P Q →
      S.HeadRows C a (D * scale k q) :=
  head_price hB

example {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (s : SlotScale q k) {D : ℝ}
    (hD : 0 ≤ D) (h : S.OrderedBounds C a D) : S.TailRows C a (D * scale k q) :=
  S.tail_rows C a s hD h

example (K : ℕ) [NeZero K] {B : ℝ} (hB : 1 ≤ B) :
  ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K), S.LinkRows C a D :=
  link_rows_price K hB

example (K : ℕ) [NeZero K] {B : ℝ} (hB : 1 ≤ B) :
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k →
    ∀ (S : Setting k K q R), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (P Q V W : CMatrix (Tape k q)),
      S.Sector C a true 1 H P Q → S.Sector C a false 1 H V W →
      S.HasFront C a V D :=
  front_a_price K hB

run_cmd do
  for n in [``Head.lens_cost, ``Setting.tail_rows, ``Head.transfer_mul, ``Head.row_weight,
    ``Head.row_lens, ``Head.single_all, ``Head.other_end, ``Head.probe_cost, ``Head.observe_all,
    ``Head.absorb_left, ``Head.absorb_right, ``Head.transfer_bound, ``Head.paired, ``Head.on_tape,
    ``Head.legs_comm, ``Head.fit_top, ``Head.fit_ref, ``Head.raw_price, ``Head.projected_price,
    ``Head.collect, ``head_price, ``Connection.contraction, ``Connection.slice_charge,
    ``Connection.read_pair, ``Connection.entry_total, ``Connection.whole, ``Connection.budget,
    ``link_rows_price, ``FirstMark.last, ``FirstMark.rare, ``FirstMark.future, ``FirstMark.charge,
    ``FirstMark.total, ``FirstMark.scalar, ``front_a_price, ``uniform_costs] do
    Verification.checkTheorem n
