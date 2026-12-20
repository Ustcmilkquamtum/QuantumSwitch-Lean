import Accuracy.TwoSidedCorrection.RecordProjection
import Accuracy.TwoSidedCorrection.LogicalOne

/-!
# The residual state and the two pure output branches

The logical A and B records have a common order in both branches. The
residual vector consists of the retained port label, unused ports, and
both programs. It is independent of the live input.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open Finset Ports Program Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E]
  {k n L : ℕ} {t C : ℝ}

abbrev Logical (T A E : Type) := (T × A) × E
abbrev Joint (k n : ℕ) (T A E : Type) :=
  ((T × A) × Unused k T (T × A)) × LiveSpare n T E

def flipRecords (T A E : Type) : Logical T A E ≃ ((T × E) × A) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def zeroOrder (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  (V ⊗ₖ (1 : Matrix A A ℂ)).submatrix (flipRecords T A E) id * U

def oneOrder (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  (U ⊗ₖ (1 : Matrix E E ℂ)) * V

omit [DecidableEq E] in
theorem zeroOrder_iso {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (zeroOrder U V)ᴴ * zeroOrder U V = 1 := by
  apply iso_mul _ hu
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hv, Matrix.one_mul, Matrix.one_kronecker_one]

omit [DecidableEq A] in
theorem oneOrder_iso {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (oneOrder U V)ᴴ * oneOrder U V = 1 := by
  apply iso_mul _ hv
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hu, Matrix.one_mul, Matrix.one_kronecker_one]

def programs (n : ℕ) (V : Matrix (T × E) T ℂ) :=
  single (E × Late n T E) (earlyVector n V) * single E (lateVector n V)

set_option synthInstance.maxSize 4096 in
def witness (n : ℕ) (η : Matrix (Words k T) (Words k T) ℂ)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :
    Matrix (Joint k n T A E) (Logical T A E) ℂ :=
  single (T × A) (unusedVector U η) ⊗ₖ programs n V

set_option synthInstance.maxSize 4096 in
def zeroBranch (n : ℕ) (R : Readout T k t C)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  witness n R.η U V * zeroOrder U V

set_option synthInstance.maxSize 4096 in
def oneBranch (n L : ℕ) (R : Readout T k t C)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  (selected k U ⊗ₖ (1 : Matrix (LiveSpare n T E) (LiveSpare n T E) ℂ)) *
    encodedOne n L R V

variable [Nonempty T] [Nonempty A] [Nonempty E]

omit [Nonempty E] in
theorem programs_iso {V : Matrix (T × E) T ℂ} (hv : Vᴴ * V = 1) :
    (programs n V)ᴴ * programs n V = 1 :=
  iso_mul (single_isometry (earlyVector_normalized V hv))
    (single_isometry (lateVector_normalized V hv))

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem witness_iso {η : Matrix (Words k T) (Words k T) ℂ} (hη : (η * ηᴴ).trace = 1)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (witness n η U V)ᴴ * witness n η U V = 1 := by
  rw [witness, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    single_isometry (unused_normalized hu η hη), programs_iso hv, Matrix.one_kronecker_one]

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem zeroBranch_iso (R : Readout T k t C)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (zeroBranch n R U V)ᴴ * zeroBranch n R U V = 1 :=
  iso_mul (witness_iso R.normalized hu hv) (zeroOrder_iso hu hv)

set_option synthInstance.maxSize 4096 in
omit [Nonempty A] [Nonempty E] [DecidableEq A] in
theorem oneBranch_iso (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (oneBranch n L R U V)ᴴ * oneBranch n L R U V = 1 := by
  apply iso_mul _ (encodedOne_iso R hL hn hs V hv)
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    selected_iso hu, Matrix.one_mul, Matrix.one_kronecker_one]

end

end QuantumSwitch.Accuracy.TwoSided.Routing
