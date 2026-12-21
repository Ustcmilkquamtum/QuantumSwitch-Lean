import Accuracy.Optimal.Precision.SignedResult
import Verification.Audit

/-! # Signed marks in arbitrary subsets and both Bell costs -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Moments Optimal.Precision
open Transcript World PhysicalPlan
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

example {K : ℕ} [NeZero K] {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) (hB : 1 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
    Prior.Allowed S.O (price q k) S.G →
    ∀ (C : Circuit k K (2*q)) (a : Tag K),
    ∀ (p : Trial K) (I : Finset (Fin q)) (i j : Bit), i ≠ j →
    ∀ T : Finset (Fin q),
      (∑ t ∈ T, ∑ x, ∑ y, ∑ z, ((S.uRow C a p I i j (x,y)).duet
        (Film.act (S.Bline C a 0 t y z) (S.uRow C a p I i j (x,z)))).re) ≤
          ((k:ℝ)^2+T.card) * (D*(k+load q k)) ∧
      (∑ t ∈ T, ∑ x, ∑ g, ∑ y, ∑ z, ((S.wRow C a p I i j (x,y) g).duet
        (Film.act (S.Bline C a 0 t y z) (S.wRow C a p I i j (x,z) g))).re) ≤
          ((k:ℝ)^2+T.card) * (D*q*k*(k+load q k)) :=
  signed_rows hc hc' hB

run_cmd do
  for n in [``Double.cut_project, ``Double.cut_trace, ``Double.cut_ratio, ``Double.back_id,
    ``Double.diagonal_cost, ``Double.back_double, ``Double.error_cost, ``Double.absorb,
    ``Double.physical, ``Double.helper_cost, ``Double.offers, ``Double.history_le,
    ``Double.history_sum, ``Double.history_raw, ``Double.transact_le, ``Double.response_le,
    ``Double.vanish, ``Double.private_le, ``Double.first, ``Double.second, ``Double.round,
    ``Double.cross_zero, ``Double.probe_inv, ``Double.damping, ``Double.helper_selected,
    ``Double.quad_sum, ``Double.Account.tilted, ``Double.Account.telescope,
    ``Double.Account.signed, ``Double.split_mark, ``Double.bill_difference, ``Double.recolored,
    ``Double.bill_price, ``Double.total_cost, ``Double.process_moment, ``Double.all_moments,
    ``Double.dominate, ``Double.install_le, ``Double.common, ``Double.lifted_cost, ``Double.prices,
    ``signed_rows_of_prices, ``signed_rows] do
    Verification.checkTheorem n
