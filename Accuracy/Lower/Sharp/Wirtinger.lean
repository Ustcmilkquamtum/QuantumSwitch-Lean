import Accuracy.Lower.Sharp.Response
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The complex mark as a Wirtinger derivative at zero

Both real-axis derivatives are obtained from actual derivative
certificates. The imaginary axis reverses the conjugate mark.
-/

open Complex Function
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {S V : Type} [DecidableEq S] [AddCommGroup V] [Module ℂ V]
  {s : Finset S} {f : (S → V) → ℂ}

def vary (s : Finset S) (R : S → V) (D E : V) (z : ℂ) (i : S) : V :=
  if i ∈ s then R i + (z • D + conj z • E) else R i

def wir (f : ℂ → ℂ) : ℂ :=
  (deriv (fun t : ℝ => f t) 0 - I * deriv (fun t : ℝ => f (t * I)) 0) / 2

theorem vary_real (s : Finset S) (R : S → V) (D E : V) (t : ℝ) :
    vary s R D E t = perturb s R (D + E) t := by
  funext i
  simp [vary, perturb, smul_add]

theorem vary_imag (s : Finset S) (R : S → V) (D E : V) (t : ℝ) :
    vary s R D E (t * I) = perturb s R (I • (D-E)) t := by
  funext i
  simp [vary, perturb, mul_smul, sub_eq_add_neg]

theorem derivative (hf : Along s f) (R : S → V) (D : V) :
    HasDerivAt (fun t : ℝ => f (perturb s R D t)) (marked s f D R) 0 := by
  have he : HasDerivAt (fun t : ℂ => f (perturb s R D t)) (marked s f D R) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact (hf.sharp_certificate R D).derivative
  exact he.comp_ofReal

theorem extract (hf : Along s f) (R : S → V) (D E : V) :
    wir (fun z => f (vary s R D E z)) = marked s f D R := by
  have hp : marked s f (D + E) R = marked s f D R + marked s f E R := by
    simpa using hf.add_smul R D E 1
  have hn : marked s f (D - E) R = marked s f D R - marked s f E R := by
    simpa [sub_eq_add_neg] using hf.add_smul R D E (-1)
  simp only [wir, vary_real, vary_imag]
  rw [(derivative hf R (D+E)).deriv, (derivative hf R (I • (D-E))).deriv, hp,
    hf.smul, hn, ← mul_assoc, ← sq, Complex.I_sq]
  ring

theorem extract_twice {A B : Finset S} (hA : Along A f) (hB : Along B f)
    (hd : Disjoint A B) (R : S → V) (D E : V) :
    wir (fun w => wir (fun z => f (vary A (vary B R D E w) D E z))) =
      marked B (marked A f D) D R := by
  simp only [extract hA, extract (hB.other hd D)]

end QuantumSwitch.Accuracy.Lower.Sharp
