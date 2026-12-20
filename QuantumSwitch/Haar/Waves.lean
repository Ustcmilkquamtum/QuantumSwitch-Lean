import QuantumSwitch.Haar.Blocks
import QuantumSwitch.Haar.Phases
import QuantumSwitch.Haar.Bernstein

/-! # Tracking both integer content differences in one scalar polynomial -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

def bandBox (N M : ℕ) : Finset Tone :=
  (Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(M:ℤ)) (M:ℤ))

variable {D N M : ℕ} {f g : ℂ → ℂ → ℂ} {u v : ℂ} {t : Tone}

theorem mem_bandBox : t ∈ bandBox N M ↔ |t.1| ≤ (N:ℤ) ∧ |t.2| ≤ (M:ℤ) := by
  simp [bandBox,abs_le]

def Wave (D N M : ℕ) (f : ℂ → ℂ → ℂ) (u : ℂ) : Prop :=
  ∃ a : Tone → ℂ, (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
    f z w = ∑ t ∈ bandBox N M, phase z w t * a t) ∧
      u = ∑ t ∈ bandBox N M, multiplier D t * a t

namespace Wave

theorem zero (D N M : ℕ) : Wave D N M (fun _ _ => 0) 0 :=
  ⟨fun _ => 0,by simp, by simp⟩

theorem add (h : Wave D N M f u) (k : Wave D N M g v) :
    Wave D N M (fun z w => f z w + g z w) (u+v) := by
  obtain ⟨a,h₁,h₂⟩ := h
  obtain ⟨b,k₁,k₂⟩ := k
  refine ⟨fun i => a i + b i,fun z w hz hw => ?_,?_⟩
  · simp only [h₁ z w hz hw,k₁ z w hz hw,mul_add,sum_add_distrib]
  simp only [h₂,k₂,mul_add,sum_add_distrib]

theorem sum {I : Type} (s : Finset I) (f : I → ℂ → ℂ → ℂ) (u : I → ℂ)
    (h : ∀ i ∈ s, Wave D N M (f i) (u i)) :
    Wave D N M (fun z w => ∑ i ∈ s, f i z w) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero D N M
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem atom (b c : Tone) (a : ℂ)
    (hz : c-b ∉ bandBox N M → a = 0) :
    Wave D N M (fun z w => conj (phase z w b) * (phase z w c * a))
      (multiplier D (c-b) * a) := by
  by_cases he : c-b ∈ bandBox N M
  · refine ⟨fun i => if c-b = i then a else 0,fun z w h₁ h₂ => ?_,?_⟩
    · dsimp only
      rw [← mul_assoc,phase_shift h₁ h₂]
      simp [mul_ite,he]
    simp [mul_ite,he]
  simpa [hz he] using zero D N M

end Wave

def bernC : ℝ := Real.exp 1 ^ 2 + 1

theorem bernC_pos : 0 < bernC := by unfold bernC; positivity

def correction (D N M : ℕ) : ℝ :=
  bernC * (N + (M : ℝ)) / D + bernC^2 * N * M / (D:ℝ)^2

theorem correction_nonneg (D N M : ℕ) : 0 ≤ correction D N M := by
  unfold correction
  have := bernC_pos
  positivity

end QuantumSwitch.Haar
