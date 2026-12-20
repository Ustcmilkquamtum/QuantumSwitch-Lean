import QuantumSwitch.Haar.Dual.Leg
import QuantumSwitch.Stinespring.Yoshida.Twirl

/-!
# The permutation frame operator

The frame operator multiplies the Haar twirl by a central element of
the symmetric group algebra. Its eigenvalues will give both the
ordinary and the distinguished-leg Gram inverses.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

/-- Keeping a distinguished left factor. -/
def amp (T : Type) [Fintype T] [DecidableEq T] {A : Type} [Fintype A] [DecidableEq A] :
    CMatrix A →ₐ[ℂ] CMatrix (T × A) where
  toFun X := (1 : CMatrix T) ⊗ₖ X
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' X Y := Matrix.kronecker_add _ _ _
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]

theorem amp_apply {A : Type} [Fintype A] [DecidableEq A] (M : CMatrix A)
    (a b : T) (x y : A) :
    amp T M (a,x) (b,y) = if a = b then M x y else 0 := by
  simp [amp, Matrix.one_apply, ite_mul]

theorem amp_star {A : Type} [Fintype A] [DecidableEq A] (M : CMatrix A) :
    (amp T M)ᴴ = amp T Mᴴ := by
  simp [amp, Matrix.conjTranspose_kronecker]

theorem amp_trace {A : Type} [Fintype A] [DecidableEq A] (M : CMatrix A) :
    (amp T M).trace = Fintype.card T * M.trace := by
  change ((1 : CMatrix T) ⊗ₖ M).trace = _
  rw [Matrix.trace_kronecker, Matrix.trace_one]

def cycle (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) : CMatrix (Words n T) :=
  ∑ g, (wires T n g).trace • wires T n g

def analyze (M : CMatrix (Words n T)) : CMatrix (Words n T) :=
  ∑ g, ((wires T n g)ᴴ * M).trace • wires T n g

theorem analyze_perm (g : Perm (Fin n)) :
    analyze (wires T n g) = cycle T n * wires T n g := by
  rw [analyze, cycle, Matrix.sum_mul,
    ← Equiv.sum_comp (Equiv.mulRight g) (fun j =>
      ((wires T n j)ᴴ * wires T n g).trace • wires T n j)]
  refine sum_congr rfl fun h _ => ?_
  rw [show Equiv.mulRight g h = h * g from rfl, map_mul, Matrix.conjTranspose_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, wires_unitary,
    ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul, Matrix.smul_mul]
  congr 1
  have ht : (wires T n h)ᴴ = (wires T n h)ᵀ := by
    ext x y
    simp [wires_apply, apply_ite]
  rw [ht, Matrix.trace_transpose]

theorem analyze_algebra {M : CMatrix (Words n T)}
    (h : M ∈ Yoshida.algebra (Yoshida.permutations T n)) :
    analyze M = cycle T n * M := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact analyze_perm g
  | zero => simp [analyze]
  | add x y _ _ ih jh =>
    rw [Matrix.mul_add, ← ih, ← jh]
    simp only [analyze, Matrix.mul_add, Matrix.trace_add, add_smul, sum_add_distrib]
  | smul a x _ ih =>
    rw [Matrix.mul_smul, ← ih]
    simp only [analyze, Matrix.mul_smul, Matrix.trace_smul, smul_assoc, Finset.smul_sum]

theorem cycle_mean [Nonempty T] (M : CMatrix (Words n T)) :
    cycle T n * Yoshida.mean M = analyze M := by
  rw [← analyze_algebra (Yoshida.mean_in_algebra M)]
  exact sum_congr rfl fun g _ => congrArg (· • wires T n g) (Yoshida.mean_trace M g)

end QuantumSwitch.Haar.Dual
