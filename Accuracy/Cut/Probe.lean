import Accuracy.Cut.Effect
import Accuracy.Cut.Reference
import Accuracy.TwoSidedCorrection.JointError

/-!
# Matrix-valued effect tests on the reference

The map selecting one output effect is kept linear even for nonphysical
matrix arguments. For a physical effect it is positive and contractive
on trace norm.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

def pick (E : CMatrix Y) (N : CMatrix (I × Y)) : CMatrix I :=
  partialTraceB (((1 : CMatrix I) ⊗ₖ E) * N)

omit [DecidableEq Y] in
theorem pick_entry (E : CMatrix Y) (N : CMatrix (I × Y)) (i j : I) :
    pick E N i j = ∑ x, ∑ y, E x y * N (i,y) (j,x) := by
  simp [pick,partialTraceB,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul]

omit [DecidableEq Y] in
theorem pick_add (E F : CMatrix Y) (N : CMatrix (I × Y)) :
    pick (E+F) N = pick E N + pick F N := by
  rw [pick,pick,pick,Matrix.kronecker_add,Matrix.add_mul,partialTraceB_add]

omit [DecidableEq Y] in
theorem pick_sub (E : CMatrix Y) (M N : CMatrix (I × Y)) :
    pick E (M-N) = pick E M - pick E N := by
  rw [pick,pick,pick,Matrix.mul_sub,partialTraceB_sub]

theorem pick_sum {B : Type} [Fintype B] (E : CMatrix Y) (N : B → CMatrix (I × Y)) :
    pick E (∑ b, N b) = ∑ b, pick E (N b) := by
  change (MatrixMap.partialTraceB I Y) (((1 : CMatrix I) ⊗ₖ E) * ∑ b, N b) = _
  rw [Matrix.mul_sum,map_sum]
  rfl

omit [DecidableEq Y] in
theorem pick_tensor (E : CMatrix Y) (N : CMatrix (I × Y)) (H : CMatrix I) :
    (H * pick E N).trace = ((H ⊗ₖ E) * N).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pick_entry,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq Y] in
theorem pick_trace (E : CMatrix Y) (N : CMatrix (I × Y)) :
    (pick E N).trace = (((1 : CMatrix I) ⊗ₖ E) * N).trace := by
  rw [← pick_tensor, Matrix.one_mul]

theorem pick_sqrt {E : CMatrix Y} (h : 0 ≤ E) (N : CMatrix (I × Y)) :
    pick E N = partialTraceB (((1 : CMatrix I) ⊗ₖ CFC.sqrt E) * N *
      ((1 : CMatrix I) ⊗ₖ CFC.sqrt E)ᴴ) := by
  let D := (1 : CMatrix I) ⊗ₖ CFC.sqrt E
  have hi (Q : CMatrix (I × Y)) : pick (1 : CMatrix Y) Q = partialTraceB Q := by
    rw [pick,Matrix.one_kronecker_one, Matrix.one_mul]
  have he (H : CMatrix I) :
      (H * pick E N).trace = (H * pick (1 : CMatrix Y) (D * N * Dᴴ)).trace := by
    rw [pick_tensor,pick_tensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle (_ * D) N Dᴴ]
    unfold D
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,sqrt_adjoint,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one,CFC.sqrt_mul_sqrt_self _ h]
  rw [← hi]
  ext i j
  simpa only [Matrix.trace_single_mul,one_smul] using he (Matrix.single j i 1)

theorem pick_nonneg {E : CMatrix Y} (he : 0 ≤ E) {N : CMatrix (I × Y)} (hn : 0 ≤ N) :
    0 ≤ pick E N := by
  rw [pick_sqrt he]
  exact (partialTraceB_posSemidef (hn.posSemidef.mul_mul_conjTranspose_same _)).nonneg

theorem pick_contract {E : CMatrix Y} (he : Good E) (N : CMatrix (I × Y)) :
    traceNorm (pick E N) ≤ traceNorm N := by
  have hg : ‖(1 : CMatrix I) ⊗ₖ CFC.sqrt E‖ ≤ 1 := by
    rw [opNorm_le_one_iff_gram_le_one, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, sqrt_adjoint, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, CFC.sqrt_mul_sqrt_self _ he.1]
    exact (good_one.tensor he).2
  rw [pick_sqrt he.1]
  refine (traceNorm_partialTraceB_le_matrix _).trans ((traceNorm_sandwich_le ..).trans ?_)
  exact mul_le_of_le_one_left (traceNorm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hg)

def probe (E : CMatrix Y) (L : MatrixMap X Y) (P : Matrix X I ℂ) : CMatrix I :=
  Matrix.of fun i j => (E * L (P * Matrix.single i j (1 : ℂ) * Pᴴ)).trace

theorem probe_entry (E : CMatrix Y) (L : MatrixMap X Y) (P : Matrix X I ℂ) (i j : I) :
    probe E L P i j = (E * L (P * Matrix.single i j (1 : ℂ) * Pᴴ)).trace := rfl

theorem probe_eq {L : MatrixMap X Y} (h : MatrixMap.IsCompletelyPositive L)
    (E : CMatrix Y) (P : Matrix X I ℂ) : probe E L P = pick E (reference L P) := by
  obtain ⟨F,rfl⟩ := MatrixMap.exists_kraus_of_choi_psd L h
  rw [reference_kraus,pick_sum]
  ext i j
  rw [probe_entry]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
    Matrix.trace_sum,Matrix.sum_apply,pick_entry]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh : F a * (P * Matrix.single i j (1 : ℂ) * Pᴴ) * (F a)ᴴ =
      (F a * P) * Matrix.single i j (1 : ℂ) * (F a * P)ᴴ := by
    simp only [Matrix.mul_assoc,Matrix.conjTranspose_mul]
  rw [hh]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.single_apply,ite_and, mul_ite, ite_mul,pure,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem probe_nonneg {E : CMatrix Y} {L : MatrixMap X Y} (he : 0 ≤ E)
    (h : MatrixMap.IsCompletelyPositive L) (P : Matrix X I ℂ) :
    0 ≤ probe E L P := by
  rw [probe_eq h]
  exact pick_nonneg he (reference_nonneg h P)

theorem probe_error {E : CMatrix Y} {L M : Channel X Y} {ε : ℝ} (he : Good E)
    (hc : CompleteBound L M ε) (P : Matrix X I ℂ) (hp : mass P = 1) :
    traceNorm (probe E L.map P - probe E M.map P) ≤ 2 * ε := by
  rw [probe_eq L.completelyPositive,probe_eq M.completelyPositive,← pick_sub]
  exact (pick_contract he _).trans (reference_close hc P hp)

theorem probe_weight {E : CMatrix Y} {L M : Channel X Y} {ε : ℝ} (he : Good E)
    (hc : CompleteBound L M ε) (P : Matrix X I ℂ) (hp : mass P = 1) :
    |(probe E L.map P).trace.re - (probe E M.map P).trace.re| ≤ ε := by
  rw [probe_eq L.completelyPositive,probe_eq M.completelyPositive,pick_trace,pick_trace]
  exact effect_error (good_one.tensor he)
    ((reference_tp L P).trans (reference_tp M P).symm) (reference_close hc P hp)

end QuantumSwitch.Accuracy.Cut
