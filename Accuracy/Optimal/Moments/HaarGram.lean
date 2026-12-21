import Accuracy.Optimal.Moments.Layers
import Accuracy.Optimal.Shared.Mean

/-!
# An isometric coefficient realization for all degrees at once

The positive square root can have a kernel. It is only used in
the forward direction, so no inverse or rank assumption is needed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Shared MeasureTheory
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace Layers
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {L : Layers}

abbrev Rows (L : Layers) (T : Type) := (i : L.labels) → L.Piece T i

variable (a : L.Rows T)

def readAt (A : CMatrix T) : Matrix Unit (L.Space T) ℂ :=
  Matrix.of fun _ x => power (L.degree x.1) A (a x.1) x.2

omit [Nonempty T] in
theorem readAt_apply (V : Haar.Frame T) (x : L.Space T) :
    readAt a V.val () x = cell (a x.1) x.2 V := rfl

def readGram (V : Haar.Frame T) := (readAt a V.val)ᴴ * readAt a V.val

omit [Nonempty T] in
theorem readGram_apply (V : Haar.Frame T) (x y : L.Space T) :
    readGram a V x y = conj (cell (a x.1) x.2 V) * cell (a y.1) y.2 V := by
  simp [readGram,Matrix.mul_apply,readAt_apply]

theorem readGram_int :
    intMat unitaryHaarMeasure (readGram a) := by
  intro x y
  simp_rw [readGram_apply]
  exact Haar.integrable ((cell_regular _ _).continuous.star.mul (cell_regular _ _).continuous)

def gram := meanMat unitaryHaarMeasure (readGram a)

theorem gram_psd : (gram a).PosSemidef :=
  (meanMat_nonneg (readGram_int a) fun _ =>
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).posSemidef

theorem gram_apply (x y : L.Space T) :
    gram a x y = Haar.pairing (cell (a x.1) x.2) (cell (a y.1) y.2) := by
  simp only [gram,meanMat_apply,readGram_apply,Haar.pairing]

private theorem block_eq_aux {n m : ℕ} (b : Words n T) (c : Words m T)
    (A : (s : ℕ) → CMatrix (Words s T))
    (hc : ∀ {t : ℕ} (u v : Words t T), Commute (orbitGram u v) (A t)) :
    let X : Matrix (Words n T) (Words m T) ℂ :=
      Matrix.of fun x y => Haar.pairing (cell b x) (cell c y)
    X * A m = A n * X := by
  intro X
  by_cases h : n = m
  · subst m
    have e : X = orbitGram b c := by
      ext x y
      exact (orbitGram_apply b x c y).symm
    rw [e]
    exact (hc _ _).eq
  · have e : X = 0 := by
      ext x y
      exact cell_orthogonal b x c y h
    rw [e,Matrix.zero_mul,Matrix.mul_zero]

theorem gram_commute (A : (s : ℕ) → CMatrix (Words s T))
    (hc : ∀ {t : ℕ} (u v : Words t T), Commute (orbitGram u v) (A t)) :
    Commute (gram a) (L.diag fun i => A (L.degree i)) := by
  apply L.commutes
  intro i j
  have e : L.block (gram a) i j =
      (Matrix.of fun x y => Haar.pairing (cell (a i) x) (cell (a j) y)) := by
    ext x y
    exact gram_apply a ⟨i,x⟩ ⟨j,y⟩
  rw [e]
  exact block_eq_aux (a i) (a j) A hc

def embed : CMatrix (L.Space T) := CFC.sqrt (gram a)

theorem embed_adjoint : (embed a)ᴴ = embed a :=
  (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq

theorem embed_gram : (embed a)ᴴ * embed a = gram a := by
  rw [embed_adjoint]
  exact CFC.sqrt_mul_sqrt_self _ (gram_psd a).nonneg

theorem embed_action (A : CMatrix T) :
    Commute (embed a) (L.action A) :=
  (gram_commute a (fun n => power n A) (fun u v => orbitGram_power u v A)).cfcₙ_nnreal NNReal.sqrt

theorem embed_gen (A : CMatrix T) :
    Commute (embed a) (L.gen A) :=
  (gram_commute a (fun n => collectiveOp n A) (fun u v => orbitGram_op u v A)).cfcₙ_nnreal NNReal.sqrt

end Layers
end QuantumSwitch.Accuracy.Optimal.Moments
