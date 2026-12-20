import Accuracy.TwoSidedCorrection.InsertionMap

/-!
# Edge estimates for (109)

The exterior correction enters as a single insertion H between external
operators D and C. Both have norm at most six, since the square of the
norm of the cutoff Bell average is at most 33.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq σ] [DecidableEq r]

def exterior (χ : Matrix σ r ℂ) (H : Blocks ι σ) (D : Matrix (ι × β) (ι × α) ℂ)
    (C : Matrix (ι × α) γ ℂ) : Matrix ((ι × β × σ) × r) γ ℂ :=
  withPorts σ r D * (correction α r H * append χ) * C

structure MomentRate (h μ t b : ℝ) : Prop where
  nonneg : 0 ≤ t
  small : t ≤ 1
  bound : 0 ≤ b
  single : Real.sqrt (2 * h) ≤ b * t
  double : Real.sqrt (180 * μ) ≤ b * t ^ 2

def cubicCoefficient (b : ℝ) :=
  (7 + 3 * Real.exp 144 * (1 + 2 * 144)) * (5832 * b) ^ 2

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem double_scaled {U : Matrix (ι × β) (ι × α) ℂ} {c : ℝ}
    (hc : 0 < c) (hu : ‖U‖ ≤ c) :
    ‖(correction β r H * (withPorts σ r U * (correction α r H * append χ)) :
      Matrix ((ι × β × σ) × r) (ι × α) ℂ)‖ ≤
      c * Real.sqrt (180 * μ) := by
  have hn : ‖(c : ℂ)⁻¹ • U‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      inv_mul_le_iff₀ hc, mul_one]
    exact hu
  have hs := m.double_norm hn
  rwa [withPorts_smul, Matrix.smul_mul, Matrix.mul_smul, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc] at hs

theorem estimated_insertions {p : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2)
    {t b : ℝ} (hb : MomentRate h μ t b) :
    InsertionBounds (correction β r H) (withPorts σ r p) (append χ)
      (1458 * b * t) (72 * b * t ^ 2) := by
  have ht := hb.nonneg
  have hB := hb.bound
  refine ⟨m.single_norm.trans ?_, m.square_norm.trans ?_, (m.double_scaled (by norm_num) hp).trans ?_, ?_⟩
  · nlinarith [hb.single]
  · nlinarith [hb.double, mul_nonneg hB (sq_nonneg t)]
  · nlinarith [hb.double, mul_nonneg hB (sq_nonneg t)]
  · rw [← Matrix.mul_assoc _ _ (correction β r H * append χ), withPorts_mul]
    refine (m.double_scaled (by norm_num) (opNorm_product hp hp)).trans ?_
    nlinarith [hb.double, mul_nonneg hB (sq_nonneg t)]

theorem estimated_edges {p : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2) (hP : pᴴ = p)
    {V : Matrix (ι × β) γ ℂ} (hv : ‖V‖ ≤ 1)
    {D : Matrix (ι × β) (ι × α) ℂ} {C : Matrix (ι × α) γ ℂ} (hd : ‖D‖ ≤ 6) (hc : ‖C‖ ≤ 6)
    {t b : ℝ} (hb : MomentRate h μ t b) :
    let A := correction β r H
    let P := withPorts σ r p
    let J := append (ι := ι) (α := β) χ
    EdgeBounds (generator A P) (secondGenerator A P) Jᴴ (Jᴴ * A) (J * V)
      (exterior χ H D C) (5832 * b * t) (5832 * b * t ^ 2) := by
  intro A P J
  have ht := hb.nonneg
  have hB := hb.bound
  have hm := m.estimated_insertions hp hb
  have h₁ : ‖exterior χ H D C‖ ≤ 2 * (1458 * b * t) := by
    have hu := (withPorts_norm (σ := σ) (r := r) D).trans hd
    refine (opNorm_product (opNorm_product hu (m.single_norm.trans hb.single)) hc).trans ?_
    nlinarith
  have h₂ : ‖A * exterior χ H D C‖ ≤ 72 * b * t ^ 2 := by
    rw [exterior, ← Matrix.mul_assoc]
    refine (opNorm_product (m.double_scaled (by norm_num) hd) hc).trans ?_
    nlinarith [hb.double, mul_nonneg hB (sq_nonneg t)]
  have h₃ : ‖A * (P * exterior χ H D C)‖ ≤ 72 * b * t ^ 2 := by
    unfold P
    rw [exterior, ← Matrix.mul_assoc _ _ C, ← Matrix.mul_assoc (withPorts σ r p),
      withPorts_mul, ← Matrix.mul_assoc]
    refine (opNorm_product (m.double_scaled (by norm_num) (opNorm_product hp hd)) hc).trans ?_
    nlinarith [hb.double]
  have h₄ : Pᴴ = P := by rw [show P = withPorts σ r p by rfl, withPorts_adjoint, hP]
  have h₅ := rotation_edges m.norm_correction ((withPorts_norm _).trans hp) hp m.hermitian h₄
    (withPorts_append _ _) hv hm h₁ h₂ h₃
  rwa [show 4 * (1458 * b * t) = 5832 * b * t by ring,
    show 81 * (72 * b * t ^ 2) = 5832 * b * t ^ 2 by ring] at h₅

theorem estimated_remainder [Nonempty ((ι × β × σ) × r)]
    {p : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2) (hP : pᴴ = p)
    {V : Matrix (ι × β) γ ℂ} (hv : ‖V‖ ≤ 1)
    {D : Matrix (ι × β) (ι × α) ℂ} {C : Matrix (ι × α) γ ℂ} (hd : ‖D‖ ≤ 6) (hc : ‖C‖ ≤ 6)
    {t b : ℝ} (hb : MomentRate h μ t b) :
    let A := correction β r H
    let P := withPorts σ r p
    let J := append (ι := ι) (α := β) χ
    let G := generator A P
    let G₂ := secondGenerator A P
    let Y := exterior χ H D C
    ‖(Jᴴ + Jᴴ * A) * NormedSpace.exp (G + G₂) * (J * V + Y) -
      numerator₂ G G₂ Jᴴ (Jᴴ * A) (J * V) Y‖ ≤ cubicCoefficient b * t ^ 3 :=
  numerator_cubic _ _ _ _ _ _ hb.nonneg hb.small (mul_nonneg (by norm_num) hb.bound)
    (m.estimated_edges hp hP hv hd hc hb)
    (rotation_generator_bound m.norm_correction ((withPorts_norm _).trans hp))

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
