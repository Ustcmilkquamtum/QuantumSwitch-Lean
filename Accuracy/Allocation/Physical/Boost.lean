import Accuracy.Allocation.Physical.Effects

/-!
# Completing both tilted Kraus representations

The parameter w is the multiplier of an erasure probability. The
additional operator has no data support, so its effect completes the
missing normalization on every complementary input.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
    (C : Layout I T) {p w : ℝ} {Z : CMatrix (Pair I)}

def shrink (p w : ℝ) := Real.sqrt ((1-w*p)/(1-p))

def subKraus (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (s t : ℝ) :
    Option (Letter I) → CMatrix T
  | none => (s:ℂ) • idle C p
  | some x => (t:ℂ) • erased C p Z x

open Classical in
def complete (C : Layout I T) (s : ℝ) : CMatrix T :=
  diagonal fun x => if onData C x then 0 else (Real.sqrt (1-s^2) : ℂ)

def boosted (C : Layout I T) (p w : ℝ) (Z : CMatrix (Pair I)) :
    Option (Option (Letter I)) → CMatrix T
  | none => complete C (shrink p w)
  | some x => subKraus C p Z (shrink p w) (Real.sqrt w) x

omit [Nonempty I] in
theorem boosted_two (p : ℝ) (Z : CMatrix (Pair I)) :
    boosted C p 2 Z = tilted C p Z := by
  funext x
  rcases x with _|(_|x) <;> rfl

theorem shrink_sq (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hw : w ≤ 2) :
    (shrink p w)^2 = (1-w*p)/(1-p) := by
  exact Real.sq_sqrt (div_nonneg (by nlinarith) (by linarith))

theorem shrink_le (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) : (shrink p w)^2 ≤ 1 := by
  rw [shrink_sq hp hp' hw',div_le_iff₀ (by linarith)]
  nlinarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem fill_effect (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (complete C (shrink p w))ᴴ * complete C (shrink p w) +
      (((shrink p w)^2:ℝ) • ((idle C p)ᴴ * idle C p) + w • effect C p) = 1 := by
  have hs := shrink_le hp hp' hw hw'
  have hx : (shrink p w)^2 * (1-p) + w*p = 1 := by
    rw [shrink_sq hp hp' hw',div_mul_cancel₀ _ (show 1-p ≠ 0 by linarith)]
    ring
  have hk : (idle C p)ᴴ * idle C p = 1 - effect C p := by
    exact eq_sub_of_add_eq (idle_effect C (by linarith : p ≤ 1))
  rw [hk]
  have ha : (Real.sqrt (1-(shrink p w)^2):ℂ) * Real.sqrt (1-(shrink p w)^2) =
      1-((shrink p w)^2:ℝ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (sub_nonneg.mpr hs)]
    simp
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : onData C i
    · simp [complete,effect,hi,← Complex.coe_smul]
      exact_mod_cast hx
    · simp only [complete,effect,← Complex.coe_smul]
      simp [hi,ha]
  · simp [complete,effect,hij]

theorem boosted_normalized (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (hz : ‖Z‖ ≤ 1/2) :
    ∑ x, (boosted C p w Z x)ᴴ * boosted C p w Z x = 1 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [boosted,subKraus,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    star_trivial,smul_smul,← sq,Real.sq_sqrt (show 0 ≤ w by linarith),
    ← Finset.smul_sum,erase_effect C hp hz,Complex.coe_smul]
  exact fill_effect C hp hp' hw hw'

end QuantumSwitch.Accuracy.Allocation.Physical
