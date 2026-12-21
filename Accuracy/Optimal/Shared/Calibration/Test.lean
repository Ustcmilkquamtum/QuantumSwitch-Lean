import Accuracy.Optimal.Shared.Calibration.SpinBound

/-! # Matrix coefficients of bounded rotations -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian

variable {T D : Type} [Fintype T] [Fintype D] [DecidableEq D]

def test (x : Vec T) (y : Vec D) : Matrix T D ℂ →ₗ[ℂ] ℂ where
  toFun A := star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)
  map_add' A B := by rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' r A := by rw [Matrix.smul_mulVec,dotProduct_smul]; rfl

theorem test_inner (x : Vec T) (A : Matrix T D ℂ) (y : Vec D) :
    test x y A = ⟪x,action A y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem test_bound {x : Vec T} {y : Vec D} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (A : Matrix T D ℂ) : ‖test x y A‖ ≤ ‖A‖ := by
  rw [test_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_
  exact ((action A).le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

theorem test_norm {A : Matrix T D ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (x : Vec T) (y : Vec D), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖test x y A‖ ≤ c) :
    ‖A‖ ≤ c := by
  change ‖action A‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro y hy
  let z := action A y
  change ‖z‖ ≤ c
  by_cases hz : z = 0
  · rwa [hz,norm_zero]
  have hb := h (NormedSpace.normalize z) y (NormedSpace.norm_normalize hz).le hy.le
  rw [test_inner] at hb
  have he : ‖⟪NormedSpace.normalize z,z⟫_ℂ‖ = ‖z‖ := by
    rw [NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left, norm_mul,
      inner_self_eq_norm_sq_to_K]
    simp [sq,hz]
  exact he.symm.trans_le hb

variable [DecidableEq T]

omit [DecidableEq T] [DecidableEq D] in
theorem test_restrict {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (x : Vec R) (y : Vec S) (L : Matrix T R ℂ) (A : Matrix T D ℂ) (M : Matrix D S ℂ) :
    test x y (Lᴴ * A * M) = test (action L x) (action M y) A := by
  change star x.ofLp ⬝ᵥ ((Lᴴ*A*M) *ᵥ y.ofLp) =
    star (L *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ M *ᵥ y.ofLp)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,star_mulVec,dotProduct_mulVec]

omit [DecidableEq T] in
theorem op_contract_left {A : Matrix T D ℂ} (ha : ‖A‖ ≤ 1)
    {X : Type} [Fintype X] [DecidableEq X] (B : Matrix D X ℂ) : ‖A*B‖ ≤ ‖B‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem op_contract_right {B : Matrix T D ℂ} (hb : ‖B‖ ≤ 1)
    {X : Type} [Fintype X] (A : Matrix X T ℂ) : ‖A*B‖ ≤ ‖A‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem adjoint_contract {A : Matrix T D ℂ} (ha : ‖A‖ ≤ 1) : ‖Aᴴ‖ ≤ 1 := by
  rwa [Matrix.l2_opNorm_conjTranspose]

theorem rotation_norm [Nonempty T] (U : Haar.Frame T) : ‖U.val‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary U.property).le

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
