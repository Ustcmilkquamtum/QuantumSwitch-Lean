import QuantumSwitch.Gaussian.Sphere

/-! # A finite net for the operator norm on an arbitrary finite-dimensional domain -/

open Module Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure TestNet (s : Finset X) : Prop where
  unit : ∀ x ∈ s, ‖x‖ = 1
  cover : ∀ x : X, ‖x‖ = 1 → ∃ y ∈ s, ‖x-y‖ ≤ 1/4

theorem TestNet.bound {s : Finset X} (hs : TestNet s) (L : X →L[ℂ] Y)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ x ∈ s, ‖L x‖ ≤ t) : ‖L‖ ≤ 2*t := by
  have he : ‖L‖ ≤ t + ‖L‖ * (1/4) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hs.cover x hx
    have hd := (L.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg L))
    rw [map_sub] at hd
    exact (norm_le_norm_sub_add (L x) (L y)).trans
      (by rw [add_comm]; exact add_le_add (h y hy) hd)
  linarith

theorem vec_net (I : Type) [Fintype I] :
    ∃ s : Finset (Vec I), TestNet s ∧ s.card ≤ 9^(2*Fintype.card I) := by
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 4)
  exact ⟨s,⟨hs.unit,by simpa [one_div] using hs.cover⟩,hs.size⟩

theorem matrix_net (K : Type) [Fintype K] [DecidableEq K] :
    ∃ s : Finset (Matrix K K ℂ), TestNet s ∧ s.card ≤ 9^(2*Fintype.card K^2) := by
  have hd : finrank ℝ (Matrix K K ℂ) = 2 * Fintype.card K^2 := by
    rw [Module.finrank_matrix,Complex.finrank_real_complex]
    ring
  obtain ⟨s,hs,hu,hc⟩ := net {M : Matrix K K ℂ | ‖M‖ = 1}
    (fun _ h => le_of_eq h) (by decide : 0 < 4)
  rw [hd] at hs
  exact ⟨s,⟨hu,by simpa [one_div] using hc⟩,hs⟩

end QuantumSwitch.Gaussian
