import Accuracy.Lower.Encoded.Program.Bilinear

/-!
# The trace-preserving part of a Kraus test
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X R I J : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
  [Fintype I] [Fintype J] (K : I → CMatrix X) (u : X × R → ℂ) (M : CMatrix (X × R))

def dissipator : ℂ :=
  Frame.test K u u M -
    (Frame.test K u (M *ᵥ u) 1 + Frame.test K (Mᴴ *ᵥ u) u 1) / 2

theorem dissipator_sum (L : J → CMatrix X) :
    dissipator (Sum.elim K L) u M = dissipator K u M + dissipator L u M := by
  simp only [dissipator,Frame.test,Fintype.sum_sum_type,runVec,Sum.elim_inl,Sum.elim_inr]
  ring

private theorem estimate3 (x y z : ℂ) {a : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) (hz : ‖z‖ ≤ a) :
    ‖x - (y+z)/2‖ ≤ 2*a := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith only [norm_add_le y z,hx,hy,hz]

theorem bound_id : Bound 1 (1 : CMatrix (X × R)) := by
  intro v
  rw [Matrix.one_mulVec,one_mul]

theorem dissipator_size {a : ℝ} (ha : 0 ≤ a) (hK : Limited (a^2) K) (hM : Bound 1 M) :
    ‖dissipator K u M‖ ≤ 2 * (a*a*weight u) := by
  have h := hM u
  have h' := hM.adjoint zero_le_one u
  rw [one_mul] at h h'
  exact estimate3 _ _ _ (bilinear_size _ _ _ _ _ ha ha (weight_nonneg u) hK hK le_rfl le_rfl hM)
    (bilinear_size _ _ _ _ _ ha ha (weight_nonneg u) hK hK le_rfl h bound_id)
    (bilinear_size _ _ _ _ _ ha ha (weight_nonneg u) hK hK h' le_rfl bound_id)

theorem dissipator_diff (L : I → CMatrix X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : Limited (a^2) K) (hL : Limited (a^2) L) (hD : Limited (b^2) (K-L))
    (hM : Bound 1 M) :
    ‖dissipator K u M - dissipator L u M‖ ≤ 2 * (2*a*b*weight u) := by
  have h := hM u
  have h' := hM.adjoint zero_le_one u
  rw [one_mul] at h h'
  have he := estimate3 _ _ _
    (test_diff _ _ _ _ _ ha hb (weight_nonneg u) hK hL hD le_rfl le_rfl hM)
    (test_diff _ _ _ _ _ ha hb (weight_nonneg u) hK hL hD le_rfl h bound_id)
    (test_diff _ _ _ _ _ ha hb (weight_nonneg u) hK hL hD h' le_rfl bound_id)
  unfold dissipator
  convert he using 2
  ring

theorem dissipator_congr (L : J → CMatrix X) (h : MatrixMap.ofKraus K = MatrixMap.ofKraus L) :
    dissipator K u M = dissipator L u M := by
  simp only [dissipator,Frame.test_trace,h]

theorem test_unit {Φ : Channel X X} (h : Φ.map = MatrixMap.ofKraus K)
    (v : X × R → ℂ) :
    Frame.test K u v 1 = overlap u v := by
  rw [Frame.test_trace,← h,Matrix.mul_one]
  change ((Φ.prod (Channel.idChannel R)).map _).trace = _
  rw [(Φ.prod (Channel.idChannel R)).tracePreserving,Matrix.trace_vecMulVec,dotProduct_comm]
  rfl

theorem channel_value {Φ : Channel X X} (h : Φ.map = MatrixMap.ofKraus K) :
    Frame.test K u u M = overlap u (M *ᵥ u) + dissipator K u M := by
  rw [dissipator,test_unit _ _ h,test_unit _ _ h,← adjoint_pair]
  ring

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
