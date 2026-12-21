import Accuracy.Optimal.Precision.PrivatePotential

/-!
# External measurements and their costs

A terminal decoder can be absorbed into every measurement operator.
It is fixed while differentiating the A answer frame. The recorded
word acts only on the isolated registers and commutes with the decoder.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

variable {q : ℕ} {X Y : Register}

structure Readout (k : ℕ) (X : Register) where
  labels : Register
  dest : labels → Register
  K : (z : labels) → Matrix (dest z) X ℂ
  total : ∑ z, (K z)ᴴ * K z ≤ 1
  dir : labels → Fin k → ℂ
  unit : ∀ z, weight (dir z) = 1

namespace Readout

variable (R : Readout k X)

abbrev pre (M : Matrix X Y ℂ) (hM : Bound 1 M) : Readout k Y where
  labels := R.labels
  dest := R.dest
  K z := R.K z * M
  total := by
    have h := (Iso.back_mono M R.total).trans (show Iso.back M 1 ≤ 1 by
      rw [Iso.back,Matrix.mul_one]
      exact hM.le_one)
    simpa only [Iso.back,Matrix.conjTranspose_mul, Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_assoc] using h
  dir := R.dir
  unit := R.unit

def asChoice {P : Chain k q} (R : Readout k P.Last) : P.Choice :=
  ⟨R.labels,R.dest,R.K,R.total,R.dir,R.unit⟩

def apply (z : R.labels) (u : Tape k q × X → ℂ) :=
  ((1 : CMatrix (Tape k q)) ⊗ₖ R.K z) *ᵥ u

def block (c e : Bit) (u : Tape k q × X → ℂ) : ℝ :=
  ∑ z, ∑ x, ∑ i, ∑ j,
    weight (R.apply z (totalMark q X c e x (R.dir z) i j *ᵥ u))

def word [NeZero k] (c e : Bit) (f : Basis k → Tape k q × X → ℂ) : ℝ :=
  ∫ V, ∑ z, ∑ x, weight (R.apply z (∑ i : Fin k, ∑ j : Fin k,
    totalMark q X c e x (R.dir z) i j *ᵥ
    fun y => Haar.D (c,i) (e,j) (fun U => f U y) V)) ∂unitaryHaarMeasure

theorem apply_pre (M : Matrix X Y ℂ) (hM : Bound 1 M) (z : R.labels)
    (u : Tape k q × Y → ℂ) :
    (R.pre M hM).apply z u =
      R.apply z (((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ u) := by
  unfold apply
  rw [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem mark_pre (M : Matrix X Y ℂ) (c e : Bit) (x : Fin k) (v : Fin k → ℂ)
    (i j : Fin k) (u : Tape k q × Y → ℂ) :
    totalMark q X c e x v i j *ᵥ (((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ u) =
      ((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ (totalMark q Y c e x v i j *ᵥ u) := by
  simp only [totalMark,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem block_pre (M : Matrix X Y ℂ) (hM : Bound 1 M) (c e : Bit)
    (u : Tape k q × Y → ℂ) :
    R.block c e (((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ u) =
      (R.pre M hM).block c e u := by
  simp only [block,mark_pre,apply_pre]

variable [NeZero k]

theorem d_mul {A B : Type} [Fintype A] (M : Matrix B A ℂ)
    {f : Basis k → A → ℂ} (hf : ∀ y, Haar.Regular (fun V => f V y))
    (i j : Data k) (V : Basis k) :
    (fun y => Haar.D i j (fun U => (M *ᵥ f U) y) V) =
      M *ᵥ (fun y => Haar.D i j (fun U => f U y) V) := by
  funext y
  simp only [Matrix.mulVec,dotProduct]
  rw [Haar.D_sum i j _ (F := fun x U => M y x * f U x)
    (fun x _ => (Haar.Regular.const _).mul (hf x))]
  simp only [Haar.D_mul i j (Haar.Regular.const _) (hf _), Haar.D_const, zero_mul, zero_add]

theorem regular_run {P : Chain k q} (D : P.Split) (y : P.State) :
    Haar.Regular (fun V => P.run V y) := by
  obtain ⟨p,hp⟩ := P.polynomial_run D.polynomial y
  rw [funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z => simpa using Haar.Regular.const (E := Data k) z
  | add p q h g => simpa only [map_add] using h.add g
  | mul_X p a h => simpa only [map_mul,MvPolynomial.eval_X] using h.mul (Haar.Regular.entry a.1 a.2)

theorem word_pre (M : Matrix X Y ℂ) (hM : Bound 1 M) (c e : Bit)
    {f : Basis k → Tape k q × Y → ℂ} (hf : ∀ y, Haar.Regular (fun V => f V y)) :
    R.word c e (fun V => ((1 : CMatrix (Tape k q)) ⊗ₖ M) *ᵥ f V) =
      (R.pre M hM).word c e f := by
  simp only [word,d_mul _ hf,mark_pre,apply_pre,Matrix.mulVec_sum]

end Readout

end QuantumSwitch.Accuracy.Optimal.Precision
