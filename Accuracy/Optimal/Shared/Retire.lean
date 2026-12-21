import Accuracy.Optimal.Shared.RetireRule

/-! # Exact total effect and contraction of the retiring instrument -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young
namespace SphereRule

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n R : ℕ}
    (F : SphereRule T n (3*R))

theorem kraus_complete (hr : 0 < R) :
    ∑ s ∈ Finset.univ.powersetCard R, ∑ j,
      (F.kraus s j)ᴴ * F.kraus s j = 1 - rowCut T n (R-1) := by
  rw [← retireRoot_normalize T n hr,symTotal,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← F.rowMap_complete s (Finset.mem_powersetCard.mp hs).2,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kraus,conjTranspose_mul,retireRoot_adjoint,Matrix.mul_assoc]

theorem complete_all (hr : 0 < R) :
    (rowCut T n (R-1))ᴴ * rowCut T n (R-1) +
      ∑ s ∈ Finset.univ.powersetCard R, ∑ j,
        (F.kraus s j)ᴴ * F.kraus s j = 1 := by
  rw [F.kraus_complete hr,rowCut_adjoint,rowCut_square,add_sub_cancel]

theorem kraus_negative (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ s ∈ Finset.univ.powersetCard R, ∑ j, lossFactor R η w (F.sample j) •
      ((F.kraus s j)ᴴ * wordPower (n-s.card) (damp w η) * F.kraus s j) ≤
        wordPower n (damp w η) * (1 - rowCut T n (R-1)) := by
  have hR := lt_of_lt_of_le Fintype.card_pos hr
  rw [← retireRoot_normalize T n hR,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← (retireRoot_tensor hR n (damp w η)).eq,Matrix.mul_assoc (retireRoot T n R),
    symTotal,Matrix.mul_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  have h := form_mono
    (F.rowMap_negative s (Finset.mem_powersetCard.mp hs).2 hr hw ha hb)
    (retireRoot T n R)
  rw [retireRoot_adjoint,Matrix.mul_sum,Matrix.sum_mul] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kraus,conjTranspose_mul,retireRoot_adjoint,Matrix.mul_assoc,
    Matrix.mul_smul,Matrix.smul_mul]

theorem negative_all (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    (rowCut T n (R-1))ᴴ * wordPower n (damp w η) * rowCut T n (R-1) +
      ∑ s ∈ Finset.univ.powersetCard R, ∑ j, lossFactor R η w (F.sample j) •
        ((F.kraus s j)ᴴ * wordPower (n-s.card) (damp w η) * F.kraus s j) ≤
          wordPower n (damp w η) := by
  refine le_trans (add_le_add le_rfl (F.kraus_negative hr hw ha hb)) (le_of_eq ?_)
  rw [rowCut_adjoint,wordPower,(rowCut_tensor n _ _).eq,Matrix.mul_assoc,rowCut_square,
    Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
