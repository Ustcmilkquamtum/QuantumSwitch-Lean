import Accuracy.Cut.Haar
import Accuracy.Cut.Return

/-!
# Embedded Bell input and controlled unitary corrections

A unitary acting on the reference can be implemented by the transpose
on the encoded input. The corresponding second-label test is identity
on the orthogonal complement.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
  (V : ReferenceIsometry I T)

def bell : Matrix T I ℂ := (root I : ℂ)⁻¹ • V.matrix

theorem bell_gram : (bell V)ᴴ * bell V = mixed I := by
  rw [bell, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul, V.isometry, smul_smul,
    ← _root_.mul_inv, ← sq, mixed, ← real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have he : (root I : ℂ)^2 = (Fintype.card I : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [he]

theorem bell_mass [Nonempty I] : mass (bell V) = 1 := by
  rw [mass,Matrix.trace_mul_comm,bell_gram,mixed_trace,Complex.one_re]

def liftU (U : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup T ℂ := by
  let D := V.matrix * U.val * V.matrixᴴ
  refine ⟨D + Code.perp V, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (D + Code.perp V)ᴴ * (D + Code.perp V) = 1
  have hd : Dᴴ * D = V.matrix * V.matrixᴴ := by
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.matrixᴴ V.matrix, V.isometry, Matrix.one_mul,
      ← Matrix.mul_assoc U.valᴴ U.val, unitary_left, Matrix.one_mul]
  have hz : Code.perp V * D = 0 := by
    simp only [D, ← Matrix.mul_assoc, Code.perp_mul, Matrix.zero_mul]
  have hw := congrArg Matrix.conjTranspose hz
  rw [Matrix.conjTranspose_mul,Code.perp_adjoint,Matrix.conjTranspose_zero] at hw
  rw [Matrix.conjTranspose_add,Code.perp_adjoint,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_add,hd,hz,hw,Code.perp_idem,add_zero,zero_add,Code.perp,add_sub_cancel]

theorem lift_apply (U : Matrix.unitaryGroup I ℂ) :
    (liftU V U).val * V.matrix = V.matrix * U.val := by
  change (V.matrix * U.val * V.matrixᴴ + Code.perp V) * V.matrix = _
  rw [Matrix.add_mul, Code.perp_mul, add_zero, Matrix.mul_assoc, V.isometry, Matrix.mul_one]

def conjugate (U : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup I ℂ := by
  refine ⟨U.valᴴᵀ, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (U.valᴴᵀ)ᴴ * U.valᴴᵀ = 1
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,← Matrix.transpose_mul,unitary_left,Matrix.transpose_one]

theorem turn (U : Matrix.unitaryGroup I ℂ) :
    (liftU V (conjugate U)).valᴴ * bell V = bell V * U.valᵀ := by
  rw [bell,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  change (V.matrix * U.valᴴᵀ * V.matrixᴴ + Code.perp V)ᴴ * V.matrix = _
  rw [Matrix.conjTranspose_add,Code.perp_adjoint,Matrix.add_mul,Code.perp_mul,add_zero,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc,V.isometry,Matrix.mul_one,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

def prepare (s : Fin 2) := inject T s * bell V

theorem prepare_mass [Nonempty I] (s : Fin 2) : mass (prepare V s) = 1 :=
  (mass_isometry (inject_iso T s) _).trans (bell_mass V)

theorem sender_left {s t : Fin 2} (h : s ≠ t) (U : Matrix.unitaryGroup T ℂ) :
    (sender h U).F * bell V = prepare V s := by
  change inject T s * 1 * bell V = _
  rw [Matrix.mul_one]
  rfl

theorem sender_right {s t : Fin 2} (h : s ≠ t) (U : Matrix.unitaryGroup I ℂ) :
    (sender h (liftU V (conjugate U))).G * bell V = prepare V t * U.valᵀ := by
  change inject T t * (liftU V (conjugate U)).valᴴ * bell V = _
  rw [Matrix.mul_assoc,turn,← Matrix.mul_assoc]
  rfl

variable {X Z W : Type} [Fintype X] [Fintype Z] [Fintype W] [DecidableEq Z]

omit [DecidableEq T] [Fintype W] [Fintype T] in
theorem rotate_sheet (M : Z → Matrix (T × W) X ℂ) (P : Matrix X I ℂ)
    (U : Matrix.unitaryGroup I ℂ) :
    sheet (fun z => M z * (P * U.valᵀ)) =
      (U.val ⊗ₖ (1 : CMatrix Z)) * sheet (fun z => M z * P) := by
  ext ⟨i,z⟩ ⟨t,w⟩
  simp only [sheet, Matrix.of_apply, ← Matrix.mul_assoc]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_comm]

omit [DecidableEq T] in
theorem rotate_hidden (M : Z → Matrix (T × W) X ℂ) (P : Matrix X I ℂ)
    (U : Matrix.unitaryGroup I ℂ) :
    hidden (sheet (fun z => M z * (P * U.valᵀ))) =
      orbitRef (hidden (sheet (fun z => M z * P))) U := by
  rw [rotate_sheet, hidden, Matrix.conjTranspose_mul, orbitRef, hidden]
  simp only [Matrix.mul_assoc]

end QuantumSwitch.Accuracy.Cut
