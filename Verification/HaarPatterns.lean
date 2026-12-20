import Paper.Lower.HaarEstimate
import QuantumSwitch.Haar.Purity
import Verification.Audit

/-! # S3.6 for actual circuit histories and the two-order interference bound -/

open QuantumSwitch QuantumSwitch.Paper.Lower QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame

example {T X L : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    (ι : T ↪ T × R) {N : ℕ} (c : Comb T X (L.tensor T) N) (e : R ↪ T × T)
    (A B : Finset (Fin N)) (z : T × X → ℂ) (l : L)
    (hr : 1000 ≤ Fintype.card R) (ht : Fintype.card R ≤ Fintype.card T)
    (hd : Disjoint A B) (hz : weight z = 1) :
    let P := Pattern.F c e A B (Flags.all T N).family z l
    let D : ℝ := (Fintype.card T : ℝ) * Fintype.card R
    let bound := haarConstant * ((Fintype.card R:ℝ) / Fintype.card T +
      (((A.card:ℝ) + B.card) / D + (A.card:ℝ)*B.card / D^2))
    distance0 ι P ≤ bound ∧ distance1 ι P ≤ bound := by
  simpa only [haarRate,Haar.degreeCost,Fintype.card_prod,Nat.cast_mul]
    using haar_estimate ι c e A B z l hr ht hd hz

run_cmd do
  for n in [``Haar.Swap.integral_swap,``Haar.Swap.exact_moment,``Haar.Swap.gram_trace,
    ``Haar.Swap.cross_integrable,``Haar.gram_cross,``Haar.order1_norm,
    ``Haar.forward_error,``Haar.backward_error,``Haar.mean_order0,
    ``Haar.control0,``Haar.control1,``Pattern.F_hom,
    ``Pattern.F_value,``Pattern.F_mixed,``Flags.bounded,
    ``Flags.v0_sub,``Flags.v1_sub,``haarConstant_pos,
    ``polynomial_estimate,``haar_estimate] do
    Verification.checkTheorem n
