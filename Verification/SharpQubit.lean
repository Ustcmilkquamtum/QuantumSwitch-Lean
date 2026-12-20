import Accuracy.Lower.Sharp.Theorem
import Verification.Audit

/-!
# Draft 2, Section S5.1, exact mixed coefficient and first-order proof

The two estimates with explicit numerical factors are checked separately
from the final positive absolute constant.
-/

open Matrix QuantumSwitch QuantumSwitch.Accuracy.Lower

variable {M N d : ℕ} {ε : ℝ}

example {c : SwitchCircuit Qubit M N} (t : Plan c) (h : c.Simulates ε)
    (hm : 0 < M) (hn : 0 < N) :
    let H := Sharp.ordered t isA false + Sharp.ordered t (other isA) false
    let u := overlap (t.key 0 0) (H *ᵥ t.key 0 1)
    Sharp.wir (fun w => Sharp.wir (fun z => Sharp.response c z w)) = u ∧
      ‖u - 1‖ ≤ (M:ℝ)*N*sSup (Sharp.discrepancies c) ∧
      (M:ℝ)*N*sSup (Sharp.discrepancies c) ≤ 2*M*N*ε :=
  Sharp.mixed_exact t h hm hn

example {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}
    (t : Plan c) (A : S → Bool) (e : Bool) {z : ℂ} (x : X)
    (hm : 0 < (names A Ω).card) (hz : ‖z‖ ≤ (Real.sqrt (names A Ω).card)⁻¹) :
    (∑ y : Y, weight (Sharp.ordered t A e *ᵥ line (t.base (probe A z)) x y)) /
      density z ^ (names A Ω).card ≤ 9 * (names A Ω).card * ((names (other A) Ω).card:ℝ) :=
  FirstOrder.ordered_bound t A e x hm hz

example (hd : 2 ≤ d) {c : SwitchCircuit (.dim d) M N}
    (h : c.Simulates ε) (hε : 0 ≤ ε) (he : ε ≤ 1/4) :
    Sharp.qubitConstant ≤ (M:ℝ)*N*(M+(N:ℝ))*ε :=
  Sharp.mixed_response_lower hd h hε he

run_cmd do
  for n in [``Sharp.moment,``Sharp.Certificate.bernstein,``Along.sharp_certificate,
    ``sharp_mixed_response,``Sharp.extract_twice,``Sharp.offdiag,``Sharp.complete_entry,
    ``Sharp.records_map,``Sharp.disk_physical,``Sharp.response_bound,
    ``Sharp.mixed_derivative,``Sharp.mixed_supremum,``Sharp.ordered_adjoint,``Sharp.ordered_acts,
    ``Sharp.private_derivative,``Sharp.mixed_exact,``FirstOrder.basis_error,``FirstOrder.minus_test,
    ``FirstOrder.private_norm,``FirstOrder.private_total,``FirstOrder.series_disk,
    ``FirstOrder.stopped,``FirstOrder.ordered_bound,``FirstOrder.adjoint_bound,
    ``FirstOrder.norm_bound,``FirstOrder.Entire.cauchy,``FirstOrder.residual_full,
    ``FirstOrder.velocity_mismatch,``FirstOrder.decomposition,``FirstOrder.remainder_full,
    ``FirstOrder.marked_full,``FirstOrder.zero_derivative,``FirstOrder.moving_derivative,
    ``FirstOrder.contraction_zero,``FirstOrder.contraction_derivative,``FirstOrder.first_zero,
    ``FirstOrder.derivative_error,``FirstOrder.projected,``FirstOrder.both_orders,
    ``Sharp.through_first_order,``Sharp.qubitConstant_pos,``Sharp.mixed_response_lower] do
    Verification.checkTheorem n
