import Accuracy.Optimal.Precision.Protocol
import Accuracy.Lower.Frame.Polarization
import Accuracy.Lower.Frame.Fresh

/-!
# Logical probes and answer inclusions

The endpoint pair is ordered as output, reference. The control and
the visible tag are included in the decoder. The residual tests
therefore also detect every wrong control, tag or stage.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker

abbrev External (k K : ℕ) := WireOut k K × Fin k
abbrev Inclusion (k K : ℕ) := Matrix (External k K) (Pair k) ℂ

def initial (k : ℕ) (a : Tag K) (b c : Bit) : External k K → ℂ :=
  fun p => if p.1 = (b,codePort (a,0,c,p.2)) then bell k else 0

theorem initial_weight [NeZero k] (a : Tag K) (b c : Bit) :
    weight (initial k a b c) = 1 := by
  rw [weight_prod_right]
  simp [weight, initial, apply_ite (‖·‖), ite_pow, bell_norm_sq, NeZero.ne k]

theorem initial_disjoint {a d : Tag K} {b c h j : Bit}
    (hne : (a,b,c) ≠ (d,h,j)) :
    overlap (initial k a b c) (initial k d h j) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨x,i⟩ _
  have hh : (b,codePort (a,0,c,i)) ≠ (h,codePort (d,0,j,i)) := by
    intro he
    simp [codePort] at he
    exact hne (by simp [he.1, he.2])
  by_cases hx : x = (b,codePort (a,0,c,i))
  · subst x
    simp [initial,hh]
  · simp [initial,hx]

variable {E : Type}

theorem run_initial (A : E → CMatrix (WireOut k K)) (a : Tag K) (b c : Bit)
    (e : E) (y : WireOut k K) (i : Fin k) :
    runVec A (initial k a b c) e (y,i) = bell k * A e y (b,codePort (a,0,c,i)) := by
  rw [runVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, ite_mul,
    mul_one, zero_mul]
  simp [initial, mul_comm]

def beam (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k) (c : Bit) :
    Matrix (WireOut k K) (Fin k) ℂ :=
  Matrix.of fun y i => if y.1 = b then axis a s V c i y.2 else 0

theorem beam_pair (a d : Tag K) (b : Bit) (s t : Fin 4) (V W : Basis k)
    (c h : Bit) (i j : Fin k) :
    ((beam a b s V c)ᴴ * beam d b t W h) i j =
      overlap (axis a s V c i) (axis d t W h j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [beam, overlap, mul_ite]

theorem beam_iso (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k) (c : Bit) :
    (beam a b s V c)ᴴ * beam a b s V c = 1 := by
  ext i j
  rw [beam_pair, axis_same]
  simp [Matrix.one_apply]

theorem beam_separate (a : Tag K) (b : Bit) {s t : Fin 4} (hst : s ≠ t)
    (V W : Basis k) (c h : Bit) :
    (beam a b s V c)ᴴ * beam a b t W h = 0 := by
  ext i j
  rw [beam_pair, axis_diff_stage _ _ hst, Matrix.zero_apply]

theorem beam_group (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k)
    {c h : Bit} (hc : c ≠ h) :
    (beam a b s V c)ᴴ * beam a b s V h = 0 := by
  ext i j
  rw [beam_pair, axis_same]
  simp [hc]

def includeAnswer (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k) (c : Bit) :
    Inclusion k K := beam a b s V c ⊗ₖ (1 : CMatrix (Fin k))

theorem answer_iso (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k) (c : Bit) :
    (includeAnswer a b s V c)ᴴ * includeAnswer a b s V c = 1 := by
  rw [includeAnswer, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    beam_iso, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]

theorem answer_separate (a : Tag K) (b : Bit) {s t : Fin 4} (hst : s ≠ t)
    (V W : Basis k) (c h : Bit) :
    (includeAnswer a b s V c)ᴴ * includeAnswer a b t W h = 0 := by
  rw [includeAnswer, includeAnswer, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    beam_separate a b hst, Matrix.zero_kronecker]

theorem answer_group (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k)
    {c h : Bit} (hc : c ≠ h) :
    (includeAnswer a b s V c)ᴴ * includeAnswer a b s V h = 0 := by
  rw [includeAnswer, includeAnswer, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    beam_group a b s V hc, Matrix.zero_kronecker]

theorem answer_apply (a : Tag K) (b : Bit) (s : Fin 4) (V : Basis k)
    (c : Bit) (v : Pair k → ℂ) (y : WireOut k K) (i : Fin k) :
    (includeAnswer a b s V c *ᵥ v) (y,i) =
      if y.1 = b then ∑ j, axis a s V c j y.2 * v (j,i) else 0 := by
  by_cases h : y.1 = b <;>
    simp [Matrix.mulVec, dotProduct, includeAnswer, beam, Matrix.one_apply,
      Fintype.sum_prod_type, h, mul_ite, ite_mul]

def upper (a : Tag K) (F : Frames k K) (c : Bit) := includeAnswer a 0 3 F.U c
def lower (a : Tag K) (F : Frames k K) (c : Bit) := includeAnswer a 0 2 F.VB c
def other (a : Tag K) (F : Frames k K) (c : Bit) := includeAnswer a 1 0 F.VA c

@[simp] theorem upper_iso (a : Tag K) (F : Frames k K) (c : Bit) :
    (upper a F c)ᴴ * upper a F c = 1 := answer_iso _ _ _ _ _

@[simp] theorem lower_iso (a : Tag K) (F : Frames k K) (c : Bit) :
    (lower a F c)ᴴ * lower a F c = 1 := answer_iso _ _ _ _ _

@[simp] theorem other_iso (a : Tag K) (F : Frames k K) (c : Bit) :
    (other a F c)ᴴ * other a F c = 1 := answer_iso _ _ _ _ _

@[simp] theorem upper_lower (a : Tag K) (F : Frames k K) (c d : Bit) :
    (upper a F c)ᴴ * lower a F d = 0 :=
  answer_separate _ _ (s := 3) (t := 2) (by decide) _ _ _ _

@[simp] theorem lower_upper (a : Tag K) (F : Frames k K) (c d : Bit) :
    (lower a F c)ᴴ * upper a F d = 0 :=
  answer_separate _ _ (s := 2) (t := 3) (by decide) _ _ _ _

theorem iso_weight {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {M : Matrix Y X ℂ} (h : Mᴴ * M = 1) (u : X → ℂ) :
    weight (M *ᵥ u) = weight u := by
  apply Complex.ofReal_injective
  rw [← overlap_self, ← overlap_self, adjoint_pair, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem iso_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {M : Matrix Y X ℂ} (h : Mᴴ * M = 1) : Bound 1 M := by
  intro u
  rw [iso_weight h, one_mul]

end QuantumSwitch.Accuracy.Optimal.Precision
