import QuantumSwitch.Young.Bell.Eigen

/-! # The two domain bounds in Supplementary Lemma S3.7 -/

open Matrix QIT Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n d : ℕ} {μ ν : YoungDiagram}

theorem level_bounds (d : ℕ) (h : Branch μ ν) :
    1 - (μ.colLen 0 : ℝ) / d ≤ level d μ ν ∧
      level d μ ν ≤ 1 + (μ.rowLen 0 : ℝ) / d := by
  obtain ⟨p,hp⟩ := h
  have hl : -(μ.colLen 0 : ℝ) ≤ (content p : ℝ) := by exact_mod_cast hp.bounds.1
  have hu : (content p : ℝ) ≤ (μ.rowLen 0 : ℝ) := by exact_mod_cast hp.bounds.2
  rw [level,hp.total,add_sub_cancel_left,sub_eq_add_neg,← neg_div]
  exact ⟨add_le_add_right (div_le_div_of_nonneg_right hl (by positivity)) _,
    add_le_add_right (div_le_div_of_nonneg_right hu (by positivity)) _⟩

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

theorem gram_bounds (μ : YoungDiagram) :
    (1 - (μ.colLen 0 : ℝ) / Fintype.card T) • occupiedPart T n μ ≤
        gram T n * occupiedPart T n μ ∧
      gram T n * occupiedPart T n μ ≤
        (1 + (μ.rowLen 0 : ℝ) / Fintype.card T) • occupiedPart T n μ := by
  rw [gram_occupied,← edge_sum,smul_sum,smul_sum]
  constructor
  · apply sum_le_sum
    intro ν _
    by_cases h : Branch μ ν
    · exact smul_le_smul_of_nonneg_right (level_bounds _ h).1 (edge_nonneg _ _)
    simp only [edge_zero h,smul_zero,le_refl]
  apply sum_le_sum
  intro ν _
  by_cases h : Branch μ ν
  · exact smul_le_smul_of_nonneg_right (level_bounds _ h).2 (edge_nonneg _ _)
  simp only [edge_zero h,smul_zero,le_refl]

omit [Nonempty T] in
theorem occupied_nonneg (μ : YoungDiagram) : 0 ≤ occupiedPart T n μ := by
  have ht := (posSemidef_conjTranspose_mul_self (occupiedPart T n μ)).nonneg
  rwa [occupied_adjoint,occupied_square] at ht

theorem gram_le :
    gram T n ≤ (1 + (n : ℝ) / Fintype.card T) • (1 : CMatrix _) := by
  have he : gram T n = ∑ μ ∈ shapes n, gram T n * occupiedPart T n μ := by
    rw [← Matrix.mul_sum,occupied_sum,Matrix.mul_one]
  rw [he,← occupied_sum,smul_sum]
  refine sum_le_sum fun μ hμ => (gram_bounds μ).2.trans ?_
  refine smul_le_smul_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_right ?_ (by positivity)) _) (occupied_nonneg _)
  exact_mod_cast (rowLen_le μ 0).trans (mem_shapes.mp hμ).le

theorem assembly_norm_sq :
    ‖assembly T n‖^2 ≤ 1 + (n : ℝ) / Fintype.card T := by
  rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact norm_of_pos_le (posSemidef_conjTranspose_mul_self _) (by positivity) gram_le

theorem norm_interval {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {A : CMatrix E} (h : A.IsHermitian) (b : ℝ)
    (hl : (-b) • (1 : CMatrix E) ≤ A) (hu : A ≤ b • (1 : CMatrix E)) :
    ‖A‖ ≤ b := by
  have ha : IsSelfAdjoint A := h
  rw [← Algebra.algebraMap_eq_smul_one] at hl hu
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A ha with hs|hs
  · exact (le_algebraMap_iff_spectrum_le ha).mp hu _ hs
  exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum ha).mp hl _ hs)

end QuantumSwitch.Young.Bell
