import Accuracy.Optimal.Sectors.Commute
import Accuracy.Optimal.Sectors.Decay

/-! # The incident states and the explicit sector statement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

/-- All tests use the same matrix-valued continuation of the actual state. -/
abbrev Field (k n : ℕ) (X : Register) :=
  CMatrix (Data k) → Tape k n × X → ℂ

def actual (F : Field k n X) : FrameFn k n X := fun V => F V.val

/-- Local input to the spectral argument. Below, every field supplied to
the main theorem is built from the two physical channels. -/
structure Calibrated (F : Field k n X) (A T : ℝ) : Prop where
  large : 4 ≤ A
  full : 1 ≤ T
  polynomial : ∀ i, Algebraic (fun U => F U i)
  weight : ∀ V : Basis k, Lower.weight (F V.val) ≤ 1
  count : ∀ (u : Axes k) (V : Basis k) {t : ℝ}, 0 < t → Real.exp t-1 ≤ 1/A →
    energy (u.shade n t ⊗ₖ (1 : CMatrix X)) (F V.val) ≤ Real.exp (A*k*T*(Real.exp t-1))
  record : ∀ (u : Axes k) (V : Basis k) {g : CMatrix (Data k)}, Near (width A T) g →
    Lower.weight (u.act n X g *ᵥ F V.val) ≤ Real.exp (exponent A*k)
  tests : ∀ (V : Basis k) {g : CMatrix (Data k)}, Tested (width A T) g →
    Lower.weight (F (V.val*g⁻¹)) ≤ Real.exp (exponent A*k)
  line : ∀ (V : Basis k) {w : Data k → ℂ}, Lower.weight w = 1 →
    Lower.weight (F (V.val*tilt w)) ≤ Real.exp (12*A*k*T)

def small (A : ℝ) := 1/A/2

def large (A : ℝ) := max 1 (2*constant A)

def threshold (A : ℝ) := 64 + 48*A

/-- Simultaneous estimates on the same isometric Haar realization.
The two orientations of each square are the ordered and reversed blocks. -/
structure Estimates (c B t₀ T : ℝ) (u : Axes k) (v : Packed L k n X) : Prop where
  commute : ∀ p r, Commute (project u L n X p) (project u L n X r)
  count : energy (cfc (fun x : ℝ => Real.exp (c*x)) (number u L n X)) v ≤
    Real.exp (B*(k*T))
  row : ∀ t : ℝ, t₀ ≤ t →
    weight (rowAbove L k n ⌊t*k*T⌋₊ X *ᵥ v) ≤ B*Real.exp (-c*t*k*T)
  squares : ∀ t : ℝ, t₀ ≤ t → ∀ s : Bool, ∀ i j : Bit, i ≠ j →
    let f a d := weight (high (quadratic (mix u L n) X s a d) (t * scale k T s) *ᵥ v)
    f i j + f j i ≤ (B/t)^k

/-- The right action is represented on the column indices of the
holomorphic polynomial, with the Haar Gram factor included in coeff. -/
def SectorBound [NeZero k] (c B t₀ T : ℝ) (f : FrameFn k n X) : Prop :=
  ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k n X),
    Tracks a f v ∧ ∀ u : Axes k, Estimates c B t₀ T u v

theorem constants (h : 4 ≤ A) :
    0 < small A ∧ small A ≤ 1/4 ∧ Real.exp (small A)-1 ≤ 1/A ∧
      1 ≤ large A ∧ 2*constant A ≤ large A ∧ 64 ≤ threshold A ∧ 48*A ≤ threshold A := by
  have ha : 0 < A := by linarith
  have hp : 0 < 1/A := by positivity
  have hu : 1/A ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h
  have he := small_exp hp.le (hu.trans (by norm_num))
  unfold small large threshold
  exact ⟨by positivity,by linarith,by linarith,le_max_left _ _,le_max_right _ _,
    by linarith,by linarith⟩

end QuantumSwitch.Accuracy.Optimal.Sectors
