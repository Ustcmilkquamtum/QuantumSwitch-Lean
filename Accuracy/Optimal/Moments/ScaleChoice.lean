import Accuracy.Optimal.Moments.PhysicalUpdate

/-! # A common choice of scale at every cut -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def stepWidth (k m : ℕ) (L : ℝ) := (m:ℝ)/(k*L)

def loss (s : ℝ) := 1-Real.exp (-s)

def strength (k : ℕ) (ℓ A D : ℝ) := 1/(4096*A*D*sizeScale k ℓ)

structure Scale (k m : ℕ) (L ℓ A D r : ℝ) (z : ℂ) : Prop where
  budget : 1 ≤ L
  wide : Real.sqrt L ≤ ℓ
  large : 1 ≤ A
  rate : 1 ≤ D
  order : m ≤ k
  weak : 0 ≤ r
  small : r ≤ 1/Real.sqrt (k*L)
  phase : ‖z‖ ≤ strength k ℓ A D

theorem strength_pos [NeZero k] {A D : ℝ} (hl : 1 ≤ ℓ) (ha : 1 ≤ A) (hd : 1 ≤ D) :
    0 < strength k ℓ A D := by
  have ha' := zero_lt_one.trans_le ha
  have hd' := zero_lt_one.trans_le hd
  have hp := sizeScale_pos (k := k) hl
  unfold strength; positivity

theorem width_le {L : ℝ} (hl : 1 ≤ L) (hm : m ≤ k) : stepWidth k m L ≤ 1 := by
  by_cases h : k = 0
  · simp [stepWidth,h]
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hp := zero_lt_one.trans_le hl
  apply (div_le_one (by positivity : 0 < (k:ℝ)*L)).mpr
  exact (Nat.cast_le.mpr hm).trans (le_mul_of_one_le_right hk.le hl)

theorem loss_bounds {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    s/2 ≤ loss s ∧ loss s ≤ s := by
  unfold loss
  constructor
  · linarith [exp_discount hs hu]
  linarith [Real.add_one_le_exp (-s)]

namespace Scale
variable [NeZero k] {L A D r : ℝ} {z : ℂ} (h : Scale k m L ℓ A D r z)
include h

omit [NeZero k] in
theorem ell : 1 ≤ ℓ := (Real.one_le_sqrt.mpr h.budget).trans h.wide

omit [NeZero k] in
theorem loss_spec : 0 ≤ loss (stepWidth k m L) ∧ loss (stepWidth k m L) ≤ 1 ∧
    stepWidth k m L / 2 ≤ loss (stepWidth k m L) ∧ loss (stepWidth k m L) ≤ stepWidth k m L := by
  have hl := zero_lt_one.trans_le h.budget
  have hs : 0 ≤ stepWidth k m L := by unfold stepWidth; positivity
  have hu := width_le h.budget h.order
  have ht := loss_bounds hs hu
  exact ⟨by linarith [ht.1],ht.2.trans hu,ht⟩

theorem phase_bound : ‖z‖ ≤ 1 / sizeScale k ℓ := by
  have hl := sizeScale_pos (k := k) h.ell
  have h₀ : 1 ≤ 4096*A*D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h.large) h.rate
  exact h.phase.trans (one_div_le_one_div_of_le hl (le_mul_of_one_le_left hl.le h₀))

theorem base : (m+m:ℕ)*(4*D*(2*‖z‖*(k*ℓ))) ≤ (m:ℝ)/(256*A*k*ℓ) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hd := zero_lt_one.trans_le h.rate
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.ell
  calc
    _ ≤ ((m+m:ℕ):ℝ)*(4*D*(2*strength k ℓ A D*(k*ℓ))) := by gcongr; exact h.phase
    _ = _ := by unfold strength sizeScale; push_cast; field_simp; ring

end Scale

end QuantumSwitch.Accuracy.Optimal.Moments
