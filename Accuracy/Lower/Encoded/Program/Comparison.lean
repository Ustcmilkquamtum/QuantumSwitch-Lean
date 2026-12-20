import Accuracy.Lower.Encoded.Program.Shift
import Accuracy.Lower.Encoded.Program.Complete

/-!
# Channel error from the successful branch and two quadratic remainder terms
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X I J Y Z : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  [Fintype Y] [Fintype Z]

theorem comparison {Φ Ψ : Channel X X}
    {A : I → CMatrix X} {B : J → CMatrix X} {b : I → ℂ} {c : J → ℂ}
    {K L : Y → CMatrix X} {N : Z → CMatrix X}
    (hΦ : Φ.map = MatrixMap.ofKraus (Sum.elim (shift A b) K))
    (hΨ : Ψ.map = MatrixMap.ofKraus (Sum.elim (shift B c) N))
    (hL : MatrixMap.ofKraus L = MatrixMap.ofKraus N)
    (ha : (meanOp A b)ᴴ = meanOp A b) (hb : (meanOp B c)ᴴ = meanOp B c)
    {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h₀ : Limited (u^2) A) (h₁ : Limited (v^2) B)
    (h₂ : Limited (w^2) K) (h₃ : Limited (w^2) L) (h₄ : Limited (z^2) (K-L)) :
    CompleteBound Φ Ψ (u^2 + v^2 + 2*w*z) := by
  apply complete_of_test hΦ hΨ
  intro R _ _ x M hM
  rw [channel_value _ _ _ hΦ,channel_value _ _ _ hΨ,dissipator_sum,dissipator_sum,
    shift_dissipator _ _ _ _ ha,shift_dissipator _ _ _ _ hb,
    ← dissipator_congr L x M N hL,add_sub_add_left_eq_sub,add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (dissipator_size A x M hu h₀ hM) (dissipator_size B x M hv h₁ hM)))
    (dissipator_diff K x M L hw hz h₂ h₃ h₄ hM)).trans_eq ?_
  ring

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
