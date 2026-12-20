import Accuracy.Allocation.Test.Input

/-! # Rotating a flag to the common final register -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

omit [DecidableEq I] [Fintype I] in
theorem F_inj (C : Layout I T) : Function.Injective C.F := by
  intro i j h
  simpa [Layout.F] using h

omit [DecidableEq I] [Fintype I] in
theorem E_inj (C : Layout I T) (d : Color) : Function.Injective (C.E d) :=
  fun _ _ h => ((flag_inj C _ _ _ _).mp h).2

theorem read_iso {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    {f : Y → X} (hf : Function.Injective f) : read f * (read f)ᴴ = 1 := by
  ext i j
  rw [read_eval]
  simp [read,Matrix.one_apply,hf.eq_iff,eq_comm]

def rotate (C : Layout I T) (d : Color) (U : CMatrix I) : CMatrix T :=
  (read C.F)ᴴ * U * read (C.E d)

theorem rot_partial (C : Layout I T) (d : Color) (U : Matrix.unitaryGroup I ℂ) :
    rotate C d U.val * (rotate C d U.val)ᴴ * rotate C d U.val = rotate C d U.val := by
  rw [rotate,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (read C.F),read_iso (F_inj C),Matrix.one_mul,
    ← Matrix.mul_assoc U.valᴴ,Cut.unitary_left,Matrix.one_mul,
    ← Matrix.mul_assoc (read (C.E d)),read_iso (E_inj C d),Matrix.one_mul]

omit [DecidableEq I] in
theorem rotate_unit (C : Layout I T) (d : Color) (U : CMatrix I) :
    rotate C d U =
      ∑ a : Pair I, U a.1 a.2 • Matrix.single (C.F a.1) (C.E d a.2) (1:ℂ) := by
  ext x y
  rw [rotate,Matrix.mul_assoc,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun j _ => by
    simp [read,Matrix.one_apply,Matrix.single_apply,ite_mul,mul_ite,ite_and,eq_comm]
    split_ifs <;> simp_all

theorem rot_F (C : Layout I T) (d : Color) (U : CMatrix I) (l : I) (y : T) :
    rotate C d U (C.F l) y =
      ∑ u, if C.E d u = y then U l u else 0 := by
  have hh : read C.F * rotate C d U = U * read (C.E d) := by
    rw [rotate,← Matrix.mul_assoc,← Matrix.mul_assoc,read_iso (F_inj C),Matrix.one_mul]
  rw [← read_eval C.F (rotate C d U) l y,hh]
  simp [Matrix.mul_apply,read,Matrix.one_apply,mul_ite]

omit [DecidableEq I] in
theorem rot_orth (C : Layout I T) (d : Color) (U : CMatrix I) (i : I) :
    rotate C d U * (put C d i)ᴴ = 0 ∧ (rotate C d U)ᴴ * put C d i = 0 := by
  rw [rotate_unit]
  constructor <;>
    simp [put,Matrix.sum_mul,Matrix.conjTranspose_sum,Matrix.conjTranspose_single,
      Layout.F,Layout.D,Layout.E,Layout.s]

theorem partial_norm {X : Type} [Fintype X] [DecidableEq X] {A : CMatrix X}
    (ha : A * Aᴴ * A = A) : ‖A‖ ≤ 1 := by
  rw [TwoSided.opNorm_le_one_iff_gram_le_one]
  refine (Cut.good_projection (by simp) ?_).2
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A,ha]

theorem plus_norm {X : Type} [Fintype X] [DecidableEq X] {A B : CMatrix X}
    (ha : A * Aᴴ * A = A) (hb : B * Bᴴ * B = B)
    (hab : A * Bᴴ = 0 ∧ Aᴴ * B = 0) {z : ℂ} (hz : ‖z‖ = 1) : ‖A + z • B‖ ≤ 1 := by
  have hba : B * Aᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hab.1
  have hba' : Bᴴ * A = 0 := by simpa using congrArg Matrix.conjTranspose hab.2
  have hzz : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  apply partial_norm
  have he : (A + z • B) * (A + z • B)ᴴ = A * Aᴴ + B * Bᴴ := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.add_mul,
      Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hzz,one_smul,
      hab.1,hba,smul_zero,zero_add,add_zero]
  rw [he]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,ha,hb,
    Matrix.mul_assoc A Aᴴ B,hab.2,Matrix.mul_assoc B Bᴴ A,hba',Matrix.mul_zero,
    zero_add,add_zero]

theorem trial_norm (C : Layout I T) (d : Color) (U : Matrix.unitaryGroup I ℂ)
    (i : I) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rotate C d U.val + z • put C d i‖ ≤ 1 := by
  refine plus_norm (rot_partial C d U) ?_ (rot_orth C d U.val i) hz
  simp [put,Matrix.conjTranspose_single]

end QuantumSwitch.Accuracy.Allocation.Test
