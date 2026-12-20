import QuantumSwitch.Haar.Waves

/-! # Bernstein's inequality in the two content variables -/

open Finset
noncomputable section
namespace QuantumSwitch.Haar

variable {D N M : ℕ} {B : ℝ}

theorem two_moments (a : Tone → ℂ)
    (h : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖∑ t ∈ bandBox N M, phase z w t * a t‖ ≤ B) :
    ‖∑ t ∈ bandBox N M, (t.1:ℂ) * a t‖ ≤ bernC * N * B ∧
    ‖∑ t ∈ bandBox N M, (t.2:ℂ) * a t‖ ≤ bernC * M * B ∧
    ‖∑ t ∈ bandBox N M, (t.1:ℂ) * ((t.2:ℂ) * a t)‖ ≤ bernC * N * (bernC * M * B) := by
  have h₁ (t) (ht : t ∈ bandBox N M) := (mem_bandBox.mp ht).1
  have h₂ (t) (ht : t ∈ bandBox N M) := (mem_bandBox.mp ht).2
  refine ⟨bernstein_band _ _ _ h₁ ?_,bernstein_band _ _ _ h₂ ?_,bernstein_band _ _ _ h₁ ?_⟩
  · intro z hz
    simpa [smul_eq_mul,phase] using h z 1 hz (by simp)
  · intro w hw
    simpa [smul_eq_mul,phase] using h 1 w (by simp) hw
  intro z hz
  have h₃ (w : ℂ) (hw : ‖w‖ = 1) :
      ‖∑ t ∈ bandBox N M, w ^ t.2 • (z ^ t.1 * a t)‖ ≤ B := by
    simpa only [phase,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using h z w hz hw
  have h₄ := bernstein_band (bandBox N M) Prod.snd (fun t => z^t.1 * a t) h₂ h₃
  simpa only [smul_eq_mul,bernC,mul_left_comm,mul_assoc,mul_comm] using h₄

theorem multiplier_sub (hD : 0 < D) (t : Tone) (a : ℂ) :
    (multiplier D t * a) / (D:ℂ)^2 - a =
      (t.1 * a) / D + (t.2 * a) / D + (t.1 * (t.2 * a)) / (D:ℂ)^2 := by
  unfold multiplier
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp
  ring

theorem Wave.bound {f : ℂ → ℂ → ℂ} {u : ℂ} (h : Wave D N M f u) (hD : 0 < D)
    (hf : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖f z w‖ ≤ B) :
    ‖u / (D:ℂ)^2 - f 1 1‖ ≤ correction D N M * B := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := two_moments (N := N) (M := M) a (B := B)
    (fun z w hz hw => by rw [← ha _ _ hz hw]; exact hf _ _ hz hw)
  have h0 : f 1 1 = ∑ t ∈ bandBox N M, a t := by simp [ha _ _ (norm_one) (norm_one),phase]
  rw [h0,Finset.sum_div,← sum_sub_distrib]
  simp only [multiplier_sub hD,sum_add_distrib,← Finset.sum_div]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  refine le_trans (add_le_add (add_le_add (div_le_div_of_nonneg_right h₁ (by positivity))
    (div_le_div_of_nonneg_right h₂ (by positivity)))
    (div_le_div_of_nonneg_right h₃ (by positivity))) ?_
  unfold correction
  exact le_of_eq (by ring)

end QuantumSwitch.Haar
