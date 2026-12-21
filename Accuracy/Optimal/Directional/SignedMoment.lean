import Accuracy.Optimal.Directional.Symbol

/-! # Signed moment at every prefix and every admissible real tilt -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable [NeZero k] [NeZero K] {R : ℕ} {X Y E : Register}

theorem signed_moment (S : Setting k K q R) (a : Tag K)
    (P : Deck (Device k K) X Y E q) (F : Frames k K) (r : P.live 0 → ℂ)
    (hr : weight r = 1) (U : Basis k) (i : Fin (q+1)) {L : ℝ}
    (hL : 1 ≤ L) (hq : load q k ≤ L) (hcap : Capacity K k R S.c L)
    (u v : Axes k) {g d : Bit} (hgd : g ≠ d) {t : ℝ} (ht : |t| ≤ slope S.B) :
    let f := prefixVector S a P F r U i
    let H := tiltLink g d (v.dir g) (v.dir d) t
    Integrable (transform f u H) (normal k) ∧
      (∫ x, transform f u H x ∂normal k) ≤
        Real.exp ((Double.rate K S.c S.B + 4) * (k + L) * t^2) := by
  intro f H
  have h' := ht.trans (slope_le S.large)
  have hs : t^2 < 1 := by nlinarith [sq_abs t,abs_nonneg t]
  obtain ⟨hi,he⟩ := transform_exact f u v hgd hs
  refine ⟨hi,he.le.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (signed_power S a P F r hr U i hL hq hcap u v ht hgd) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (determinant_bound v hgd h')
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha := zero_le_one.trans (Double.large_rate K S.c S.B)
  have hl := zero_le_one.trans hL
  nlinarith only [show 0 ≤ Double.rate K S.c S.B * k * t^2 by positivity,
    mul_nonneg hl (sq_nonneg t)]

theorem emission_mass (S : Setting k K q R) (a : Tag K)
    (P : Deck (Device k K) X Y E q) (F : Frames k K) (r : P.live 0 → ℂ)
    (hr : weight r = 1) (U : Basis k) (i : Fin (q+1)) (u : Axes k) :
    let f := prefixVector S a P F r U i
    Integrable (density f u) (normal k) ∧ (∫ x, density f u x ∂normal k) = 1 := by
  intro f
  obtain ⟨h,he⟩ := density_mass f u
  exact ⟨h,he.trans (((procedure_split S a P F r).weight_eq U i).trans
    (procedure_normalized S a P F r hr))⟩

end QuantumSwitch.Accuracy.Optimal.Directional
