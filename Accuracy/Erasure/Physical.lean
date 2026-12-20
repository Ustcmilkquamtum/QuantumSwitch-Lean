import Accuracy.Erasure.Records
import Accuracy.Cut.Measurements

/-! # The score lower bound with only the three physical tests as hypotheses -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

variable {T X Y : Register} {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  (V : ReferenceIsometry I T) (e : T) (c : Comb T X Y n) (P : Matrix X I ℂ)
  (U : ReferenceIsometry I Y)

/-- The three inequalities of the erasure experiment. A record block keeps
every erased letter coherently. Only the transmission/erasure pattern is
dephased. The weights are squared norms of unnormalized vectors. -/
def Physical (c₀ ε : ℝ) : Prop :=
  ∀ K : CMatrix I, IsUnit K → (1 - Kᴴ * K).PosDef →
    1 - Kᴴ * K ≤ (1/4 : ℝ) • (1 : CMatrix I) →
      let E := 1 - Kᴴ * K
      let N := records V e c P K (CFC.sqrt E)
      (∑ j, traceNorm (decouple (hidden (N j)))) ≤ c₀ * Real.sqrt ε ∧
      (∑ j, mass (applyOut (Code.perp U) (N j))) ≤ E.trace.re / Fintype.card I + c₀ * ε ∧
      (∑ j, mass (applyOut U.matrixᴴ (N j) -
          projection K (applyOut U.matrixᴴ (N j)))) ≤ c₀ * ε

theorem strict {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/8) {K L : CMatrix I} (h : Test p K L) :
    IsUnit K ∧ (1 - Kᴴ * K).PosDef ∧
      1 - Kᴴ * K ≤ (1/4 : ℝ) • (1 : CMatrix I) ∧ CFC.sqrt (1 - Kᴴ * K) = L := by
  have hd : 1 - Kᴴ * K = Lᴴ * L := by rw [h.complete, sub_sub_cancel]
  have he := h.upper.trans (smul_le_smul_of_nonneg_right
    (by linarith : 2*p ≤ 1/4) (zero_le_one' (CMatrix I)))
  have ha : (3/4 : ℝ) • (1 : CMatrix I) ≤ Kᴴ * K := by
    rw [h.complete,le_sub_iff_add_le]
    refine (add_le_add_right he _).trans ?_
    rw [← add_smul,show (3:ℝ)/4 + 1/4 = 1 by norm_num,one_smul]
  have hu := (positive_definite (by norm_num) ha).isUnit
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hu
  rw [hd]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu),
    positive_definite hp h.lower,he,?_⟩
  exact CFC.sqrt_unique (by rw [h.hermitian]) h.positive

variable [Nonempty I] {c₀ ε : ℝ}

theorem physical_tests (hw : mass P ≤ 1) (h : Physical V e c P U c₀ ε)
    {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/8) {K L : CMatrix I} (ht : Test p K L) :
    Measurements U (mass P) c₀ ε p n K L (records V e c P K L) := by
  obtain ⟨hu, he, he', hs⟩ := strict hp hq ht
  specialize h K hu he he'
  dsimp only at h
  rw [hs] at h
  have hsum : Kᴴ * K + Lᴴ * L = 1 := by rw [ht.complete,sub_add_cancel]
  refine ⟨records_weight V e c P hsum,?_,h.1,?_,?_⟩
  · refine (records_count V e c P hsum (by positivity) ht.upper).trans ?_
    simpa [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (n : ℝ) * (2*p))
  · have hl : (code L).trace.re = (1 - Kᴴ * K).trace.re / Fintype.card I := by
      rw [code,real_trace_smul,Matrix.trace_transpose,ht.complete,
        sub_sub_cancel,div_eq_inv_mul]
    rw [hl,view,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
    simp only [← off_trace]
    exact h.2.1
  · have hk : 0 < (code K).trace.re := by linarith [code_trace_sum ht,(code_trace ht).2]
    rw [view,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
    simp only [← gap_trace U hk]
    exact h.2.2

/-- At the selected initial outcome the normalized Bell input and all
preprocessing are represented by the fixed amplitudes `P x i`. This
conclusion holds even for an arbitrary fixed matrix of the stated mass. -/
theorem physical_lower (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ mass P) (hw' : mass P ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c₀) (h : Physical V e c P U c₀ ε) :
    rate c₀ * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) :=
  Cut.lower U (records V e c P) hk hw hw' hε he (records_degree c) (records_poly V e c P)
    (fun _ hp hq _ _ => physical_tests V e c P U hw' h hp hq)

end QuantumSwitch.Accuracy.Erasure
