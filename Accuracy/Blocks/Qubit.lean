import Accuracy.Blocks.Choice

/-!
# Reading the full qubit in its selected basis

The private history now has no extra erasure flag in the target.
The same physical channel construction may put the erased output
on the first basis state of the data itself.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score TwoSided

abbrev Q := Fin 2

variable {T : Register} (g : Q ≃ T) {J : Type} {W : J → Register} {m q : J → ℕ}

def basis : ReferenceIsometry Q T := ReferenceIsometry.ofInjective g g.injective

theorem basis_onto : (basis g).matrix * (basis g).matrixᴴ = 1 := by
  ext x y
  obtain ⟨i,rfl⟩ := g.surjective x
  obtain ⟨j,rfl⟩ := g.surjective y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp [basis,ReferenceIsometry.ofInjective,Matrix.one_apply,
    apply_ite,eq_comm]

theorem basis_flag :
    (basis g).matrix * Matrix.single (0 : Q) (0 : Q) (1 : ℂ) * (basis g).matrixᴴ =
      Matrix.single (g 0) (g 0) (1 : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp [basis,ReferenceIsometry.ofInjective,Matrix.single_apply,
    apply_ite,ite_and,eq_comm]
  split_ifs <;> simp_all

def embed := (1 : CMatrix Q) ⊗ₖ (basis g).matrix

theorem embed_iso : (embed g)ᴴ * embed g = 1 := by
  rw [embed,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,(basis g).isometry,Matrix.one_mul,Matrix.one_kronecker_one]

def decode (X : View Q T W m) : View Q Q W m := fun j => applyOut (basis g).matrixᴴ (X j)

theorem decode_hidden (X : View Q T W m) (j : J) :
    hidden (decode g X j) = hidden (X j) := by
  rw [decode,applyOut_hidden,Matrix.conjTranspose_conjTranspose,basis_onto,
    Matrix.transpose_one,Matrix.one_kronecker_one,Matrix.mul_one]
  rfl

theorem decode_poly {X : CMatrix Q → CMatrix Q → View Q T W m} (h : Cut.Polynomial X q) :
    Cut.Polynomial (fun K L => decode g (X K L)) q := by
  intro j i a
  simp only [decode,applyOut_entry]
  apply span_sum
  intro t
  exact Submodule.smul_mem _ _ (h j i (t,a.2))

theorem decode_view [Fintype J] (X : View Q T W m) :
    view (decode g X) = (embed g)ᴴ * view X * embed g := by
  simp only [view,decode,applyOut_visible,embed,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul]

def bare (K L : CMatrix Q) :=
  ket K * (ket K)ᴴ + code L ⊗ₖ Matrix.single (0 : Q) (0 : Q) (1 : ℂ)

theorem bare_eq (K L : CMatrix Q) :
    ideal (basis g) (g 0) K L = embed g * bare K L * (embed g)ᴴ := by
  rw [bare,Matrix.mul_add,Matrix.add_mul,ideal,inBell,embed,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,basis_flag]

variable {J : Register} {S : Type} [DecidableEq S] {a : S → Bool}
  {Ω : Finset S} {c : Machine S T Ω} {D : Events T J} {s : Fin 2} {ε : ℝ}

def observed (D : Events T J) (s : Fin 2) (K L : CMatrix Q) :=
  decode g (emitted (basis g) (g 0) D s K L)

theorem observed_test (d : Routes a c J D) (hc : Consecutive a c)
    (h : Simulates a c s ε) {K L : CMatrix Q} (ht : Kᴴ * K + Lᴴ * L = 1)
    {E : CMatrix (Q × Q)} (he : Good E) :
    (E * view (observed g D s K L)).trace.re ≤ (E * bare K L).trace.re + ε := by
  have hw := emitted_test (basis g) (g 0) d hc h ht
    (he.compress _ (opNorm_le_one_of_isometry (embed_iso g)))
  rw [cycle,cycle,bare_eq,← Matrix.mul_assoc (embed g)ᴴ,← Matrix.mul_assoc (embed g)ᴴ,
    embed_iso,Matrix.one_mul,
    Matrix.mul_assoc (bare K L),embed_iso,Matrix.mul_one] at hw
  rw [observed,decode_view]
  exact hw

end QuantumSwitch.Accuracy.Blocks
