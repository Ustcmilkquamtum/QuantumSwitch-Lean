import QuantumSwitch.Haar.Forms
import QuantumSwitch.Haar.BiLevels

/-! # Phase isometry for both full Haar averaging and conditional input orbits -/

open Finset Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

theorem bip_phases {A : Type} (s : Finset A) (f : A → Cont L)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → bip (f i) (f j) = 0)
    (w : A → ℂ) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    bip (∑ i ∈ s, w i • f i) (∑ i ∈ s, w i • f i) =
      bip (∑ i ∈ s, f i) (∑ i ∈ s, f i) := by
  classical
  simp only [bip_sum_left,bip_sum,bip_smul_left,bip_smul,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases he : i = j
  · subst j
    rw [← mul_assoc,mul_comm (w i),Complex.conj_mul',hw i hi]
    simp
  rw [hf j hj i hi (Ne.symm he),mul_zero,mul_zero]

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  {n m : ℕ} {p q : BiPoly E K} {b c : Tone}

theorem bip_components (M N : Model E K L) (hp : p ∈ component E K n m b)
    (hq : q ∈ component E K n m c) (hne : b ≠ c) :
    bip (M.two N p) (M.two N q) = 0 := by
  refine (Form.of_maps (M.two N).toLinearMap (M.two N).toLinearMap).ext_tensor
    Form.zero ?_ hp hq
  intro u hu v hv g hg r hr
  change bip (M.two N _) (M.two N _) = 0
  rw [Model.two_ip]
  by_cases h : b.1 = c.1
  · rw [level_orthogonal N hv hr (fun he => hne (Prod.ext h he)),mul_zero]
  rw [level_orthogonal M hu hg h,zero_mul]

theorem norm_components (M N : Model E K L) (s : Finset Tone)
    {f : Tone → BiPoly E K} (hf : ∀ i ∈ s, f i ∈ component E K n m i)
    (w : Tone → ℂ) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    ‖embedL L (M.two N (∑ i ∈ s, w i • f i))‖ =
      ‖embedL L (M.two N (∑ i ∈ s, f i))‖ := by
  have h := bip_phases s (fun i => M.two N (f i))
    (fun i hi j hj hne => bip_components _ _ (hf i hi) (hf j hj) hne) w hw
  have he (g : Cont L) : bip g g = (↑(‖embedL L g‖^2) : ℂ) := by rw [bip_sq,embedL_sq]
  rw [he,he,Complex.ofReal_inj] at h
  simp only [map_sum,map_smul] at h ⊢
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def phase (z w : ℂ) (t : Tone) : ℂ := z ^ t.1 * w ^ t.2

theorem phase_norm {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t : Tone) :
    ‖phase z w t‖ = 1 := by simp [phase,norm_zpow,hz,hw]

theorem phase_shift {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (b c : Tone) :
    conj (phase z w b) * phase z w c = phase z w (c-b) := by
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have he : conj (phase z w b) * phase z w b = 1 := by
    rw [Complex.conj_mul',phase_norm hz hw]
    simp
  rw [eq_inv_of_mul_eq_one_left he]
  simp only [phase,Prod.fst_sub,Prod.snd_sub,zpow_sub₀ hz₀,zpow_sub₀ hw₀,div_eq_mul_inv,
    _root_.mul_inv_rev]
  ac_rfl

end QuantumSwitch.Haar
