import Accuracy.Optimal.Moments.Ready
import Accuracy.Optimal.Moments.Drift

/-! # Calibration of the record and visible-frame probes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def width (A L : ℝ) := Real.sqrt (16*A*L)
def exponent (A : ℝ) := 11*A
def constantRate (A : ℝ) := mixRate (exponent A)

theorem width_sq {T : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ T) : width A T ^2 = 16*A*T := by
  have ha' := zero_le_one.trans ha
  have hl' := zero_le_one.trans hl
  exact Real.sq_sqrt (by positivity)

theorem width_wide {T : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ T) : Real.sqrt T ≤ width A T := by
  unfold width
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) (by linarith))

theorem width_ge {T : ℝ} (ha : 1 ≤ A) (hl : 1 ≤ T) : 1 ≤ width A T :=
  (Real.one_le_sqrt.mpr hl).trans (width_wide ha hl)

theorem exponent_nn (ha : 1 ≤ A) : 0 ≤ exponent A := by unfold exponent; linarith

theorem constantRate_ge (ha : 1 ≤ A) : 1 ≤ constantRate A := mixRate_ge (exponent_nn ha)

theorem load_id (q : ℕ) : (k:ℝ)^2 * load q k = q := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  unfold load
  field_simp

namespace Chain

variable {P : Chain k q} {D : P.Split}

structure DataBounds (D : P.Split) (A r : ℝ) : Prop where
  large : 1 ≤ A
  full : 1 ≤ load q k
  nn : 0 ≤ r
  small : r ≤ 1/Real.sqrt (k*load q k)
  normalized : weight P.start ≤ 1
  controlled : P.Controlled A
  localGood : ∀ i, (D.slot i).Local A r

namespace DataBounds
variable (h : DataBounds D A r)
include h

omit [NeZero k] in
theorem width_bound : 1 ≤ width A (load q k) := width_ge h.large h.full

omit [NeZero k] in
theorem tilt_count (u : Axes k) (V : Basis k) (t : Fin (q+1)) {g : CMatrix (Data k)}
    (hg : Near (width A (load q k)) g) :
    weight (u.act t.val (P.X t) g *ᵥ P.state V t) ≤ Real.exp (exponent A*k) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hw := zero_lt_one.trans_le h.width_bound
  obtain ⟨E,hE,he⟩ := hg.gram h.width_bound
  have hs : 11/width A (load q k)^2 ≤ 1/A := by
    rw [width_sq h.large h.full,div_le_div_iff₀ (by positivity) ha]
    nlinarith only [h.full,ha,mul_le_mul_of_nonneg_left h.full ha.le]
  refine (h.controlled.exponential u V (by positivity) hs t g hE he).trans ?_
  rw [width_sq h.large h.full]
  apply Real.exp_le_exp.mpr
  have h₁ : 1 ≤ A := h.large
  rw [exponent,show A*k*load q k*(11/(16*A*load q k)) = 11/16*(k:ℝ) by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k),(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem parameter : r ≤ 1/Real.sqrt (load q k) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.one_le (n := k)
  have hl := zero_lt_one.trans_le h.full
  exact h.small.trans (one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (le_mul_of_one_le_left hl.le hk)))

end DataBounds
end Chain

end QuantumSwitch.Accuracy.Optimal.Moments
