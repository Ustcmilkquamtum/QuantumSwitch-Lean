import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QuantumSwitch.Gaussian.Net
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Extending estimates on finite spherical nets -/

open Finset NormedSpace Module
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Vec (I : Type) := EuclideanSpace ℂ I

structure SphereNet (q : ℕ) (s : Finset (Vec I)) : Prop where
  size : s.card ≤ (2*q+1)^(2*Fintype.card I)
  unit : ∀ x ∈ s, ‖x‖ = 1
  cover : ∀ x : Vec I, ‖x‖ = 1 → ∃ y ∈ s, ‖x-y‖ ≤ (q:ℝ)⁻¹

theorem sphere_net (I : Type) [Fintype I] {q : ℕ} (hq : 0 < q) :
    ∃ s : Finset (Vec I), SphereNet q s := by
  have hd : finrank ℝ (Vec I) = 2 * Fintype.card I := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Vec I), Complex.finrank_real_complex,
      finrank_euclideanSpace]
  obtain ⟨s,hs,hu,hc⟩ := net {x : Vec I | ‖x‖ = 1}
    (fun _ h => le_of_eq h) hq
  rw [hd] at hs
  exact ⟨s,hs,hu,hc⟩

theorem SphereNet.upper {s : Finset (Vec J)} {q : ℕ} (h : SphereNet q s)
    (L : Vec J →L[ℂ] Vec I) {t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ s, ‖L x‖ ≤ t) :
    ‖L‖ ≤ t + ‖L‖ * (q:ℝ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h.cover x hx
  have hf := (L.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg L))
  rw [map_sub] at hf
  exact (norm_le_norm_sub_add (L x) (L y)).trans
    (by rw [add_comm]; exact add_le_add (hs y hy) hf)

theorem SphereNet.dual {s : Finset (Vec I)} (h : SphereNet 4 s)
    (z : Vec I) {t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ s, ‖⟪x,z⟫_ℂ‖ ≤ t) :
    ‖z‖ ≤ (4/3)*t := by
  by_cases hz : z = 0
  · subst z; simp; positivity
  obtain ⟨y,hy,hzy⟩ := h.cover (NormedSpace.normalize z) (norm_normalize hz)
  have hf := (norm_inner_le_norm (𝕜 := ℂ) (NormedSpace.normalize z-y) z).trans
    (mul_le_mul_of_nonneg_right hzy (norm_nonneg _))
  rw [inner_sub_left] at hf
  have h0 : ‖⟪NormedSpace.normalize z,z⟫_ℂ‖ = ‖z‖ := by
    rw [NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left, norm_mul, inner_self_eq_norm_sq_to_K]
    simp [sq, hz]
  have hn := norm_le_norm_sub_add ⟪NormedSpace.normalize z,z⟫_ℂ ⟪y,z⟫_ℂ
  rw [h0] at hn
  norm_num at hf
  linarith only [hs y hy,hn,hf]

theorem net_bilinear {s : Finset (Vec I)} {r : Finset (Vec J)}
    (h : SphereNet 4 s) (g : SphereNet 4 r) (L : Vec J →L[ℂ] Vec I)
    {t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ s, ∀ y ∈ r, ‖⟪x,L y⟫_ℂ‖ ≤ t) : ‖L‖ ≤ 2*t := by
  have hu := g.upper L (t := (4/3)*t) (by positivity)
    (fun y hy => h.dual (L y) ht (fun x hx => hs x hx y hy))
  norm_num at hu
  linarith

theorem SphereNet.stable {s : Finset (Vec J)} (h : SphereNet 16 s)
    (L : Vec J →L[ℂ] Vec I) {n : ℝ} (hn : 0 ≤ n)
    (hs : ∀ x ∈ s, 3/4 * n ≤ ‖L x‖^2 ∧ ‖L x‖^2 ≤ 5/4 * n) (x : Vec J) :
    n/4 * ‖x‖^2 ≤ ‖L x‖^2 ∧ ‖L x‖^2 ≤ 4*n * ‖x‖^2 := by
  let r := Real.sqrt n
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = n := Real.sq_sqrt hn
  have hh := h.upper L (t := 3/2*r) (by positivity) (fun y hy => by
    nlinarith only [he,(hs y hy).2, hr, norm_nonneg (L y),hn])
  norm_num at hh
  have hu : ‖L‖ ≤ 2*r := by linarith only [hh,hr]
  have hunit (v : Vec J) (hv : ‖v‖ = 1) : r/2 ≤ ‖L v‖ := by
    obtain ⟨y,hy,hyv⟩ := h.cover v hv
    have h₁ : 3/4*r ≤ ‖L y‖ := by
      nlinarith only [(hs y hy).1,he,hn,hr,norm_nonneg (L y)]
    rw [norm_sub_rev] at hyv
    have h₂ := (L.le_opNorm (y-v)).trans (mul_le_mul hu hyv (norm_nonneg _) (by positivity))
    rw [map_sub] at h₂
    norm_num at h₂
    linarith only [h₁,h₂, norm_le_norm_sub_add (L y) (L v),hr]
  constructor
  · by_cases hx : x = 0
    · simp [hx]
    have hz := mul_le_mul_of_nonneg_left (hunit _ (norm_normalize hx)) (norm_nonneg x)
    have hrw : ‖x‖ * ‖L (NormedSpace.normalize x)‖ = ‖L x‖ := by
      rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, ← L.map_smul_of_tower,
        norm_smul_normalize]
    rw [hrw] at hz
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hz 2)
    rw [mul_pow,div_pow,he]
    exact le_of_eq (by ring)
  · refine (pow_le_pow_left₀ (norm_nonneg _)
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg x))) 2).trans ?_
    rw [mul_pow,mul_pow,he]
    norm_num

end QuantumSwitch.Gaussian
