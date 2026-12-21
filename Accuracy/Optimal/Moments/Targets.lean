import Accuracy.Optimal.Moments.Holomorphic
import Accuracy.Optimal.Moments.RecordWeight
import Accuracy.Optimal.Moments.Coordinates

/-!
# The conditional estimates used in the large-budget experiment

The released tape does not include any complementary record. All such
records and the flags identifying the tape pattern can be stored in the
remaining memory. Thus a measurement on that memory may depend on the
pattern. It is independent of the frame.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Shared MeasureTheory
open scoped ComplexConjugate MatrixOrder ComplexOrder Kronecker

variable {k q : ℕ}

def mark (c e : Bit) (x : Fin k) (v : Fin k → ℂ) (i j : Fin k) :
    CMatrix (Release k) :=
  ∑ y : Fin k, conj (v y) •
    Matrix.single (some (c,x,i) : Release k) (some (e,y,j)) (1 : ℂ)

def totalMark (n : ℕ) (E : Register) (c e : Bit) (x : Fin k)
    (v : Fin k → ℂ) (i j : Fin k) : CMatrix (Tape k n × E) :=
  collectiveOp n (mark c e x v i j) ⊗ₖ (1 : CMatrix E)

namespace Chain
variable (P : Chain k q)

abbrev Last := P.X (Fin.last q)
abbrev State := Tape k q × P.Last

/-- The outcome can control the direction, but cannot act on the tape. -/
structure Choice where
  outcomes : Register
  dest : outcomes → Register
  K : (z : outcomes) → Matrix (dest z) P.Last ℂ
  total : ∑ z, (K z)ᴴ * K z ≤ 1
  dir : outcomes → Fin k → ℂ
  unit : ∀ z, weight (dir z) = 1

def block (c e : Bit) (x : Fin k) (v : Fin k → ℂ) (i j : Fin k)
    (V : Basis k) : P.State → ℂ :=
  totalMark q P.Last c e x v i j *ᵥ P.run V

def word (c e : Bit) (x : Fin k) (v : Fin k → ℂ) (V : Basis k) : P.State → ℂ :=
  ∑ i : Fin k, ∑ j : Fin k, totalMark q P.Last c e x v i j *ᵥ
    fun y => Haar.D (c,i) (e,j) (fun U => P.run U y) V

variable {P}

def Choice.measure (K : P.Choice) (z : K.outcomes) (u : P.State → ℂ) :=
  ((1 : CMatrix (Tape k q)) ⊗ₖ K.K z) *ᵥ u

def Choice.blockCost (K : P.Choice) (c e : Bit) (V : Basis k) : ℝ :=
  ∑ z, ∑ x, ∑ i, ∑ j,
    weight (K.measure z (P.block c e x (K.dir z) i j V))

def Choice.wordCost [NeZero k] (K : P.Choice) (c e : Bit) : ℝ :=
  ∫ V, ∑ z, ∑ x, weight (K.measure z (P.word c e x (K.dir z) V))
    ∂unitaryHaarMeasure

end Chain

/-- The right column for the array of test transfers in (hprows). -/
def RecordEstimate : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A → P.Split →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e → ∀ V : Basis k,
        K.blockCost c e V ≤ B * (k : ℝ)^3 * load q k

/-- Lemma S5.12 in the form used for (hpprefixbound).
The application has L ≥ √k, which eventually implies L ≥ log²(2k). -/
def PrefixEstimate : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
      ∀ (z : ℝ), 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) →
      ∀ (P : Chain k q), weight P.start ≤ 1 → P.Controlled A →
      ∀ (D : P.Split), (∀ s, (D.slot s).Local A z) →
      ∀ (K : P.Choice) (c e : Bit), c ≠ e →
        K.wordCost c e ≤ B * (q : ℝ)^2

end QuantumSwitch.Accuracy.Optimal.Moments
