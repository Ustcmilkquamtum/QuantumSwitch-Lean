import Accuracy.Optimal.Sectors.Trace

/-! # Testing the installed B device on both probes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

namespace Second

open Gaussian
variable {g : CMatrix (Data k)} {c : Bit} {w : Data k → ℂ}

theorem mass_probe (V : Basis k) (hl : 1 ≤ ℓ) (hg : Tested ℓ g) (c : Bit) :
    mass (V.val*g⁻¹) c ≤ k+5/ℓ^2 := by
  have hℓ := zero_lt_one.trans_le hl
  rcases hg.inverse hl with ⟨u,a,r,hr,hr',he⟩ | ⟨u,a,b,hne,he⟩
  · have hs : 1/ℓ^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hl)
    rw [he]
    refine (mass_radial V u a hr (hr'.trans hs) c).trans ?_
    rw [show 5/ℓ^2 = 5*(1/ℓ^2) by ring]
    linarith only [hr,hr']
  rw [he]
  refine (mass_shear V u hne (by positivity) ((div_le_one hℓ).mpr hl) c).trans_eq ?_
  ring

open Precision
variable {K : ℕ} [NeZero k] [NeZero K]
  (F : Frames k K) (V : Basis k)

theorem box_test (ha : 1 ≤ A) (ht : 1 ≤ T) (hg : Tested (width A T) g) :
    let D := box F (V.val*g⁻¹)
    innerStep (T := Device k K) D D ≤ (1+(11/T)*(A/k)) • (1 : CMatrix (Port k K)) := by
  have ha' := zero_lt_one.trans_le ha
  have ht' := zero_lt_one.trans_le ht
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine box_le _ _ (by positivity) fun c => (mass_probe V (width_ge ha ht) hg c).trans ?_
  rw [width_sq ha ht]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 5/T := div_le_div_of_nonneg_left (by norm_num) ht' (by
      linarith only [mul_le_mul_of_nonneg_right ha ht'.le,ht'])
    _ ≤ 22*A/T := div_le_div_of_nonneg_right (by linarith only [ha]) ht'.le
    _ = _ := by
      field_simp
      norm_num

theorem box_ray (ha : 1 ≤ A) (hw : weight w = 1) :
    let D := box F (V.val*tilt w)
    innerStep (T := Device k K) D D ≤ (1+12*(A/k)) • (1 : CMatrix (Port k K)) := by
  have ha' := zero_lt_one.trans_le ha
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine box_le _ _ (by positivity) fun c => (mass_ray V hw c).trans ?_
  rw [show 2*(k:ℝ)*(12*(A/k)) = 24*A by
    field_simp
    norm_num]
  linarith only [ha]

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
