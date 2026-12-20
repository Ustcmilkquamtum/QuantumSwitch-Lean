import Accuracy.Allocation.Test.Selection
import Accuracy.Cut.Flags

/-! # Completing an arbitrary contraction and its reset to channels -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical


open Circuit

variable {X Y R J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] [Fintype J]

theorem single_norm (x : X) (y : Y) : ‖(Matrix.single y x (1:ℂ))‖ ≤ 1 := by
  rw [TwoSided.opNorm_le_one_iff_gram_le_one,conjTranspose_single]
  simpa [Cut.flag] using (Cut.flag_good x).2

theorem gram_sub {K : CMatrix X} (hk : ‖K‖ ≤ 1) : 0 ≤ 1 - Kᴴ * K :=
  sub_nonneg.mpr ((TwoSided.opNorm_le_one_iff_gram_le_one _).mp hk)

def complete (s : X) (K : CMatrix X) (hk : ‖K‖ ≤ 1) : Channel X X where
  map := ad K + Cut.outcome s (1 - Kᴴ * K)
  completelyPositive := Cut.cp_add (MatrixMap.ofKraus_completelyPositive _)
    (Cut.outcome_cp _ (gram_sub hk))
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (Cut.cp_add
    (MatrixMap.ofKraus_completelyPositive _) (Cut.outcome_cp _ (gram_sub hk)))
  tracePreserving := by
    intro ρ
    rw [LinearMap.add_apply,ad_apply,Matrix.trace_add,Cut.outcome_trace,Matrix.sub_mul,
      Matrix.one_mul,Matrix.trace_sub,Matrix.trace_mul_cycle,add_sub_cancel]

theorem remainder (s : X) {K : CMatrix X} (hk : ‖K‖ ≤ 1) :
    MatrixMap.IsCompletelyPositive ((complete s K hk).map - ad K) := by
  change MatrixMap.IsCompletelyPositive (ad K + _ - ad K)
  rw [add_sub_cancel_left]
  exact Cut.outcome_cp _ (gram_sub hk)

def resetOp (s : X) (K : CMatrix X) (j : X) := Matrix.single s j (1:ℂ) * K

theorem reset_map (s : X) (K : CMatrix X) :
    MatrixMap.ofKraus (resetOp s K) = Cut.outcome s (Kᴴ * K) := by
  apply LinearMap.ext
  intro ρ
  rw [Cut.outcome_apply, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle ρ]
  have h (j : X) : resetOp s K j * ρ * (resetOp s K j)ᴴ =
      (K * ρ * Kᴴ) j j • Cut.flag s := by
    calc
      _ = Matrix.single s j 1 * (K * ρ * Kᴴ) * Matrix.single j s 1 := by
        simp [resetOp,conjTranspose_single,Matrix.mul_assoc]
      _ = _ := by
        generalize K * ρ * Kᴴ = W
        ext a b
        by_cases ha : s = a <;> by_cases hb : s = b <;>
          simp [Matrix.mul_apply,Matrix.single_apply,Cut.flag,ha,hb,ite_and,ite_mul,mul_ite,eq_comm]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,h,← sum_smul]
  rfl

theorem reset_pair (s : X) {K : CMatrix X} (hk : ‖K‖ ≤ 1) :
    (Cut.certain s).map - MatrixMap.ofKraus (resetOp s K) =
      (complete s K hk).map - ad K := by
  change Cut.outcome s 1 - _ = ad K + Cut.outcome s (1 - Kᴴ * K) - ad K
  rw [reset_map,add_sub_cancel_left,sub_eq_iff_eq_add,← Cut.outcome_add,sub_add_cancel]

omit [DecidableEq Y] in
theorem value_le_one (A : Channel X X) (P : Matrix X R ℂ) (hp : mass P = 1)
    (B : Matrix Y (R × X) ℂ) (hb : ‖B‖ ≤ 1) :
    value P B A.map ≤ 1 := by
  refine (pair_mono ((TwoSided.opNorm_le_one_iff_gram_le_one B).mp hb)
    (Cut.reference_nonneg A.completelyPositive P)).trans_eq ?_
  rw [Matrix.one_mul,Cut.reference_tp]
  exact hp

end QuantumSwitch.Accuracy.Allocation.Test
