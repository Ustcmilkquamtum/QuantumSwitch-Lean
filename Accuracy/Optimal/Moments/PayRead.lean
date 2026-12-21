import Accuracy.Optimal.Moments.CommonNet

/-! # The scalar norm penalty as an expectation of the collective measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def viewGram (L : Layers) (k n : ℕ) (X : Register) (x : Sample k) :=
  liftOp X (gauge L k n (collectiveK x))

def visible (L : Layers) (k n : ℕ) (X : Register) :=
  ((L.rep (Data k)).right (Tape k n)).left X

theorem visible_law (L : Layers) (k n : ℕ) (X : Register) :
    Law (visible L k n X) (viewGram L k n X) := by
  have he : viewGram L k n X = fun x => (1 : CMatrix X) ⊗ₖ
      (L.measureEffect x ⊗ₖ (1 : CMatrix (Tape k n))) := by
    funext x
    rw [viewGram,gauge_eq]
    rfl
  rw [he]
  exact ((L.law _).right _).left _

omit [NeZero k] in
theorem observed_gram (ξ : Packed L k q X) (x : Sample k) :
    weight (observed ξ x) = energy (viewGram L k q X x) ξ := by
  rw [observed,← energy_gram,lift_adj,← lift_mul,meter_square,viewGram]

def readWeight (ξ : Packed L k q X) (x : Sample k) := weight (observed ξ x)

omit [NeZero k] in
theorem observed_total (ξ : Packed L k q X) :
    Integrable (readWeight ξ) (standard (Data k × Data k)) ∧
    (∫ x, readWeight ξ x ∂standard (Data k × Data k)) = weight ξ := by
  rw [show readWeight ξ = _ from funext (observed_gram ξ)]
  rw [← energy_one ξ]
  exact (visible_law L k q X).total.pair ξ ξ

namespace Panel

variable (p : Panel k ℓ)

def cover (t : ℝ) (x : Sample k) :=
  (8*ℓ)^2 * (2*t^2+8*Real.exp (-t)*p.fee x)

omit [NeZero k] in
theorem cover_le (t : ℝ) (ht : 0 ≤ t) (hne : c ≠ e) (x : Sample k) :
    ‖outcome c e false x‖^2 ≤ p.cover t x := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (outcome_norm c e false x) 2).trans
  simpa only [den,ite_eq_right hne.symm] using! p.square_bound x e c ht

omit [NeZero k] in
theorem paid (hl : 1 ≤ ℓ) (t : ℝ) (ξ : Packed L k q X)
    (hw : weight ξ ≤ B)
    (he : ∀ G, Tested ℓ G → energy ((visible L k q X).act G⁻¹) ξ ≤ B) :
    Integrable (fun x => p.cover t x * readWeight ξ x) (standard (Data k × Data k)) ∧
      (∫ x, p.cover t x * readWeight ξ x ∂standard (Data k × Data k)) ≤
        (8*ℓ)^2 * (2*t^2*weight ξ+8*Real.exp (-t)*(overhead k * B)) := by
  let R := visible L k q X
  have hf := ((visible_law L k q X).weighted p hl ((8*ℓ)^2) (2*t^2) (8*Real.exp (-t))).pair ξ ξ
  have hh (x : Sample k) : p.cover t x * readWeight ξ x =
      energy (p.cover t x • viewGram L k q X x) ξ := by rw [energy_scalar,readWeight,observed_gram]
  simp_rw [hh]
  refine ⟨hf.1,le_trans (le_of_eq hf.2) ?_⟩
  change energy (((8*ℓ)^2) • ((2*t^2) • (1 : CMatrix (X × Cloud L k q)) +
      (8*Real.exp (-t)) • premium p R)) ξ ≤ _
  rw [energy_scalar,energy_add,energy_scalar,energy_scalar,energy_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (premium_bound p hl hw he) (by positivity)) _) (sq_nonneg _)

end Panel

end QuantumSwitch.Accuracy.Optimal.Moments
