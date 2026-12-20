import QuantumSwitch.Haar.Dual.Gram
import QuantumSwitch.Gaussian.Assignments

/-!
# Permutation Gram matrix and the Haar projection

Here the cycle operator is written in permutation coordinates. Its Gram
matrix has the cycle-count entries in the accuracy note. On a word with
distinct letters one recovers each coefficient, so the matrix is invertible
through degree equal to the alphabet size.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def permColumns (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    Matrix (Words n T × Words n T) (Perm (Fin n)) ℂ :=
  Matrix.of fun x g => wires T n g x.1 x.2

def permGram (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    CMatrix (Perm (Fin n)) := (permColumns T n)ᴴ * permColumns T n

theorem permGram_trace (T : Type) [Fintype T] [DecidableEq T] (g h : Perm (Fin n)) :
    permGram T n g h = ((wires T n g)ᴴ * wires T n h).trace := by
  simp only [permGram, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, permColumns,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [sum_comm]

theorem wires_trace (T : Type) [Fintype T] [DecidableEq T] (g : Perm (Fin n)) :
    (wires T n g).trace = (Fintype.card T : ℂ) ^ Gaussian.cycles g := by
  rw [Matrix.trace, ← Gaussian.colors]
  refine sum_congr rfl fun w _ => ?_
  have he : w = w ∘ g.symm ↔ ∀ i, w i = w (g i) := by
    constructor
    · intro h i
      simpa using (congrFun h (g i)).symm
    · intro h
      funext i
      simpa using (h (g.symm i)).symm
  rw [Matrix.diag_apply, wires_apply, Gaussian.weight_ite]
  by_cases e : ∀ i, w i = w (g i)
  · simp only [he, ite_eq_left e]
  · simp only [he, ite_eq_right e]

theorem permGram_apply (T : Type) [Fintype T] [DecidableEq T] (g h : Perm (Fin n)) :
    permGram T n g h = (Fintype.card T : ℂ) ^ Gaussian.cycles (g⁻¹ * h) := by
  rw [permGram_trace, wires_unitary, ← map_mul, wires_trace]

def synthesize (T : Type) [Fintype T] [DecidableEq T] (v : Perm (Fin n) → ℂ) :
    CMatrix (Words n T) := ∑ g, v g • wires T n g

theorem read_coefficients (w : Fin n ↪ T) (v : Perm (Fin n) → ℂ) (g : Perm (Fin n)) :
    synthesize T v (w ∘ g.symm) w = v g := by
  have he (h : Perm (Fin n)) : w ∘ g.symm = w ∘ h.symm ↔ g = h := by
    constructor
    · intro he
      have he' : g.symm = h.symm := Equiv.ext fun i => w.injective (congrFun he i)
      simpa using congrArg Equiv.symm he'
    · rintro rfl
      rfl
  simp [synthesize, Matrix.sum_apply, wires_apply, he]

theorem cycle_synthesize (T : Type) [Fintype T] [DecidableEq T] (v : Perm (Fin n) → ℂ) :
    cycle T n * synthesize T v = synthesize T (permGram T n *ᵥ v) := by
  simp only [synthesize, Matrix.mul_sum, Matrix.mul_smul, ← analyze_perm, analyze,
    Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, permGram_trace]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
  rw [mul_comm]

variable [Nonempty T]

theorem permGram_unit (hn : n ≤ Fintype.card T) : IsUnit (permGram T n) := by
  let w := (Fin.castLEEmb hn).trans (Fintype.equivFin T).symm.toEmbedding
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v u he
  have hs : synthesize T v = synthesize T u := by
    apply cycle_cancel
    rw [cycle_synthesize, cycle_synthesize, he]
  funext g
  rw [← read_coefficients w v g, hs, read_coefficients]

/-- Haar twirling in the vectorized permutation basis. -/
theorem mean_by_gram (hn : n ≤ Fintype.card T) (M : CMatrix (Words n T)) :
    Yoshida.mean M = synthesize T
      ((permGram T n)⁻¹ *ᵥ fun g => ((wires T n g)ᴴ * M).trace) := by
  apply cycle_cancel
  rw [cycle_mean, cycle_synthesize, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (permGram_unit hn)),
    Matrix.one_mulVec]
  rfl

end QuantumSwitch.Haar.Dual
