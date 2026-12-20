import Accuracy.TwoSidedCorrection.TensorGram

/-!
# The three-fold unitary commutant in coordinates

The proof here and in CubeMerge and CubeExpansion is finite-dimensional.
Diagonal phases enforce coordinate support. Permutations move a column
with three distinct labels to any other such column. Finally a two-label
unitary and the support property merge repeated labels. This avoids a
general representation-theoretic theorem for the third tensor power.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- T commutes with U⊗U⊗U for every unitary U. -/
def CubeSymmetry (T : Tensor3 ι) : Prop :=
  ∀ U : Matrix ι ι ℂ, Uᴴ * U = 1 → ∀ a c e b k f,
    ∑ x, ∑ y, ∑ z, T a c e x y z * (U x b * U y k * U z f) =
      ∑ x, ∑ y, ∑ z, U a x * U c y * U e z * T x y z b k f

def ZeroColumn (T : Tensor3 ι) (x y z : ι) : Prop :=
  ∀ a c e, T a c e x y z = 0

theorem model_symmetry (s t : Fin 3 → ℂ) : CubeSymmetry (model (ι := ι) s t) := by
  intro U _ a c e b k f
  simp [model, add_mul, mul_add, ite_mul, mul_ite, ite_and, sum_add_distrib, sum_ite_irrel]
  ring

theorem CubeSymmetry.sub {T S : Tensor3 ι} (ht : CubeSymmetry T) (hs : CubeSymmetry S) :
    CubeSymmetry (fun i j k a b c => T i j k a b c - S i j k a b c) := by
  intro U hu a c e b k f
  simp only [sub_mul, mul_sub, sum_sub_distrib, ht U hu, hs U hu]

def phase (p i : ι) : ℂ := if i = p then Complex.I else 1

theorem phase_unitary (p : ι) : (Matrix.diagonal (phase p))ᴴ * Matrix.diagonal (phase p) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = p <;> simp [Matrix.diagonal_apply, Matrix.one_apply, phase, hi]

omit [Fintype ι] in
theorem phase_one_iff (p i j k : ι) :
    phase p i * phase p j * phase p k = 1 ↔ i ≠ p ∧ j ≠ p ∧ k ≠ p := by
  have hI : Complex.I ≠ 1 := by
    intro h
    simpa using congrArg Complex.im h
  have hnI : -Complex.I ≠ 1 := by
    intro h
    simpa using congrArg Complex.im h
  by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hk : k = p <;>
    simp [phase, hi, hj, hk, hI, hnI, Complex.I_mul_I] <;> norm_num

variable {T : Tensor3 ι}

theorem CubeSymmetry.support (ht : CubeSymmetry T) {a c e b k f : ι}
    (h : T a c e b k f ≠ 0) (p : ι) :
    (a ≠ p ∧ c ≠ p ∧ e ≠ p) ↔ (b ≠ p ∧ k ≠ p ∧ f ≠ p) := by
  have hh := ht _ (phase_unitary p) a c e b k f
  simp [Matrix.diagonal_apply, ite_mul, mul_ite] at hh
  rw [mul_comm (T a c e b k f)] at hh
  rw [← phase_one_iff, ← phase_one_iff, mul_right_cancel₀ h hh]

/-- The six entries of the unique candidate expansion are read off from a
single distinct column. -/
def evenCoeffs (T : Tensor3 ι) (x y z : ι) : Fin 3 → ℂ :=
  ![T x y z x y z, T z x y x y z, T y z x x y z]

def oddCoeffs (T : Tensor3 ι) (x y z : ι) : Fin 3 → ℂ :=
  ![T y x z x y z, T x z y x y z, T z y x x y z]

theorem CubeSymmetry.distinct_column (ht : CubeSymmetry T) {x y z : ι}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a c e : ι) :
    T a c e x y z = model (evenCoeffs T x y z) (oddCoeffs T x y z) a c e x y z := by
  by_cases hx : a = x ∨ c = x ∨ e = x
  · by_cases hy : a = y ∨ c = y ∨ e = y
    · by_cases hz : a = z ∨ c = z ∨ e = z
      · rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          rcases hz with hz | hz | hz <;> try solve | grind
        all_goals
          subst a c e
          simp [model, evenCoeffs, oddCoeffs, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
      · push Not at hz
        have h₀ : T a c e x y z = 0 := by
          by_contra h
          exact ((ht.support h z).mp hz).2.2 rfl
        simp [model, h₀, Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2]
    · push Not at hy
      have h₀ : T a c e x y z = 0 := by
        by_contra h
        exact ((ht.support h y).mp hy).2.1 rfl
      simp [model, h₀, Ne.symm hy.1, Ne.symm hy.2.1, Ne.symm hy.2.2]
  · push Not at hx
    have h₀ : T a c e x y z = 0 := by
      by_contra h
      exact ((ht.support h x).mp hx).1 rfl
    simp [model, h₀, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2]

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
