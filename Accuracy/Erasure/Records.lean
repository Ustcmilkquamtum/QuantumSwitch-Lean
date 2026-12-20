import Accuracy.Erasure.Comb

/-! # The dephased histories of the purified comb -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

variable {T X Y : Register} {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  (V : ReferenceIsometry I T) (e : T) (c : Comb T X Y n) (P : Matrix X I ℂ)

abbrev times (c : Comb T X Y n) := (purification c).masks
abbrev path (c : Comb T X Y n) (j : times c) := (purification c).path j

def records (K L : CMatrix I) :
    View I Y (fun _ : times c => c.env) (fun j => (path c j).m) :=
  fun j => sheet fun z => (path c j).eval (trial V e K L) z * P

theorem records_degree (j : times c) : (path c j).q ≤ n :=
  (Nat.le_add_left _ _).trans (((purification c).mask_degree j).trans_eq (purification_length c))

theorem records_poly : Cut.Polynomial (records V e c P) (fun j => (path c j).q) := by
  intro j i a
  simp only [records,sheet, Matrix.of_apply,Matrix.mul_apply]
  apply span_sum
  intro r
  exact span_mul ((path c j).homogeneous V e a r) _

theorem records_trace (K L : CMatrix I) (j : times c) :
    (hidden (records V e c P K L j)).trace =
      ((path c j).operation (trial V e K L) (P * Pᴴ)).trace := by
  rw [records,hidden_sheet_trace]
  simp only [Path.operation,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.trace_sum,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem records_weight {K L : CMatrix I} (ht : Kᴴ * K + Lᴴ * L = 1) :
    ∑ j, (hidden (records V e c P K L j)).trace.re = mass P := by
  have hh := purification_trace c (channel V e K L ht) (P * Pᴴ)
  rw [channel_run,Prefix.expand,LinearMap.sum_apply,Matrix.trace_sum] at hh
  simp only [records_trace,← Complex.re_sum]
  exact congrArg Complex.re hh

theorem records_count {K L : CMatrix I} (ht : Kᴴ * K + Lᴴ * L = 1)
    {b : ℝ} (hb : 0 ≤ b) (he : Lᴴ * L ≤ b • (1 : CMatrix I)) :
    ∑ j, ((path c j).m : ℝ) * (hidden (records V e c P K L j)).trace.re ≤
      (n : ℝ) * b * mass P := by
  have hh := purification_count c (channel V e K L ht) _ (trial_rare V e K L hb he) _
    (posSemidef_self_mul_conjTranspose P)
  rw [channel_run,Prefix.count,LinearMap.sum_apply,Matrix.trace_sum,Complex.re_sum] at hh
  refine le_trans (le_of_eq ?_) hh
  apply Finset.sum_congr rfl
  intro j _
  rw [records_trace,LinearMap.smul_apply,Matrix.trace_smul,smul_eq_mul,Complex.mul_re]
  simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]


end QuantumSwitch.Accuracy.Erasure
