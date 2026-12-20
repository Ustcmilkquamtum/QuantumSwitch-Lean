import Accuracy.Lower.Frame.GoodSet
import Accuracy.Lower.Frame.HilbertSchmidt

/-!
# Fixed margins for the physical metrics

All perturbation estimates use Hilbert–Schmidt distance. Padding and
reshuffling preserve this distance. A perturbation of length k/4 in
the standard Gaussian coordinates is small enough for both singular
value bounds and for the physical inverse estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {h k : ℕ} {I : Type} [Fintype I]

def euclid (x : I → ℂ) := (EuclideanSpace.equiv I ℂ).symm x

def scale (k : ℕ) : ℝ := (64 * (k:ℝ))⁻¹

def sampled (x : Sample h k) : BlockArray h k := (scale k : ℂ) • Gaussian.array x

def Region (h k : ℕ) : Set (Sample h k) :=
  {x | ‖shell x‖ ≤ 32*k ∧ LowerRows (sampled x) ∧ Bound ((3/64:ℝ)^2) (sampled x)ᴴ}

theorem hs_distance (x y : Sample h k) :
    hsWeight (Gaussian.array x - Gaussian.array y) = dist (euclid x) (euclid y)^2 := by
  rw [dist_eq_norm,euclid,euclid,← map_sub,weight_l2]
  conv => rhs; rw [weight_prod]
  rfl

theorem shell_distance (x y : Sample h k) :
    ‖shell x - shell y‖ ≤ dist (euclid x) (euclid y) := by
  refine Bound.norm_le ((hs_bound _).mono ?_) dist_nonneg
  change hsWeight (realign (Gaussian.array x - Gaussian.array y)) ≤ _
  rw [hs_realign,hs_distance]

theorem scale_pos (k : ℕ) [NeZero k] : 0 < scale k := by
  unfold scale
  have hk : 0 < (k:ℝ) := by exact_mod_cast (NeZero.pos k)
  positivity

theorem sampled_action [NeZero k] (x : Sample h k) (v : Pair h → ℂ) :
    weight ((sampled x)ᴴ *ᵥ v) = (scale k)^2 * weight ((Gaussian.array x)ᴴ *ᵥ v) := by
  rw [sampled,Matrix.conjTranspose_smul,Matrix.smul_mulVec,weight_scale,norm_star,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos k)]

theorem sampled_norm [NeZero k] (x : Sample h k) :
    ‖realign (sampled x)‖ = scale k * ‖shell x‖ := by
  change ‖(scale k : ℂ) • shell x‖ = _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos k)]

theorem region_physical [NeZero k] (hk : h ≤ k) {x : Sample h k} (hx : x ∈ Region h k) :
    ∃ G : Geometry k, G.Z = pad hk (sampled x) := by
  apply pad_physical
  rw [sampled_norm]
  refine (mul_le_mul_of_nonneg_left hx.1 (scale_pos k).le).trans (le_of_eq ?_)
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  unfold scale
  field_simp
  norm_num

theorem stable_rows [NeZero k] {x y : Sample h k} (hy : y ∈ Good h k)
    (hd : dist (euclid x) (euclid y) ≤ (k:ℝ)/4) :
    LowerRows (sampled x) ∧ Bound ((3/64:ℝ)^2) (sampled x)ᴴ := by
  let A := (Gaussian.array x)ᴴ
  let B := (Gaussian.array y)ᴴ
  have hm : Bound (((k:ℝ)/4)^2) (A-B) := by
    have ht := (hs_bound (Gaussian.array x - Gaussian.array y)).mono
      ((hs_distance x y).le.trans (pow_le_pow_left₀ dist_nonneg hd 2))
    rw [show A - B = (Gaussian.array x - Gaussian.array y)ᴴ by
      rw [Matrix.conjTranspose_sub]]
    exact ht.adjoint (by positivity)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have he (v : Pair h → ℂ) :
      ((k:ℝ)/4)^2 * weight v ≤ weight (A *ᵥ v) ∧
        weight (A *ᵥ v) ≤ (3*k:ℝ)^2 * weight v := by
    obtain ⟨hl,hu⟩ := hy.2 v
    have hm' := hm v
    rw [Matrix.sub_mulVec] at hm'
    have ha := weight_add_le (B *ᵥ v) (A *ᵥ v - B *ᵥ v)
    rw [add_sub_cancel] at ha
    have hb := weight_add_le (A *ᵥ v) (-(A *ᵥ v - B *ᵥ v))
    rw [← sub_eq_add_neg,sub_sub_cancel,weight_neg] at hb
    change _ ≤ weight (B *ᵥ v) at hl
    change weight (B *ᵥ v) ≤ _ at hu
    constructor
    · linarith only [hl,hm',hb]
    · linarith only [ha,hu,hm',mul_nonneg (sq_nonneg (k:ℝ)) (weight_nonneg v)]
  constructor
  · intro v
    rw [sampled_action]
    refine (le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left (he v).1 (sq_nonneg (scale k)))
    unfold scale
    field_simp
    ring
  · intro v
    rw [sampled_action]
    refine (mul_le_mul_of_nonneg_left (he v).2 (sq_nonneg _)).trans (le_of_eq ?_)
    unfold scale
    field_simp

theorem good_neighborhood [NeZero k] {x y : Sample h k} (hy : y ∈ Good h k)
    (hd : dist (euclid x) (euclid y) ≤ (k:ℝ)/4) : x ∈ Region h k := by
  refine ⟨?_,stable_rows hy hd⟩
  have ht := (shell_distance x y).trans hd
  have hu := norm_add_le (shell x - shell y) (shell y)
  rw [sub_add_cancel] at hu
  linarith only [hy.1,ht,hu,Nat.cast_nonneg k (α := ℝ)]

end QuantumSwitch.Accuracy.Lower.Frame
