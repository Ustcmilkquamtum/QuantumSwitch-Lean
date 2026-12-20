import Accuracy.Allocation.Test.Rotate

/-! # A coherent trial with a rotated flag and a phase on the data input -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def outF (C : Layout I T) : Matrix I T.controlled ℂ :=
  read (fun i => ((0:Fin 2),C.F i))

def outE (C : Layout I T) (d : Color) : Matrix I T.controlled ℂ :=
  read (fun i => ((1:Fin 2),C.E d i))

theorem outF_norm (C : Layout I T) : ‖outF C‖ ≤ 1 :=
  read_norm fun _ _ h => F_inj C (congrArg Prod.snd h)

theorem outE_norm (C : Layout I T) (d : Color) : ‖outE C d‖ ≤ 1 :=
  read_norm fun _ _ h => E_inj C d (congrArg Prod.snd h)

omit [DecidableEq I] in
theorem rot_s (C : Layout I T) (d : Color) (U : CMatrix I) (x : T) :
    rotate C d U x C.s = 0 := by
  simp [rotate_unit,Matrix.sum_apply,Layout.s,Layout.E]

theorem rot_product (C : Layout I T) (d : Color) (U : CMatrix I) (X : CMatrix T)
    (l : I) (y : T) :
    (rotate C d U * X) (C.F l) y = ∑ u, U l u * X (C.E d u) y := by
  rw [Matrix.mul_apply]
  simp only [rot_F,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem rot_ideal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (x : Option (Letter I))
    (d : Color) (i : I) (U : CMatrix I) (z : ℂ) (V : CMatrix T)
    (hv : Admissible C.s (rotate C d U + z • put C d i) V) (l : I) :
    z * (V * Physical.kraus C p Z x) (C.F l) (C.D d i) =
      ∑ u, U l u * (Physical.kraus C p Z x * V) (C.E d u) C.s := by
  have hn (u : I) : C.E d u ≠ C.s := by simp [Layout.s,Layout.E]
  have hf : C.F l ≠ C.s := by simp [Layout.F,Layout.s]
  rcases hv with rfl|rfl|h
  · have he (u : I) : (Physical.kraus C p Z x * rotate C d U) (C.E d u) C.s = 0 := by
      simp [Matrix.mul_apply,rot_s]
    have hp' : (put C d i * Physical.kraus C p Z x) (C.F l) (C.D d i) = 0 := by
      simp [put,Matrix.mul_apply,Layout.F,Layout.D]
    have hi (u : I) : (Physical.kraus C p Z x * put C d i) (C.E d u) C.s =
        Physical.kraus C p Z x (C.E d u) (C.D d i) := by
      simp [Matrix.mul_apply,put,Matrix.single_apply,mul_ite]
    simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,he,hp',hi,zero_add,mul_zero,add_zero,
      rot_product,mul_sum]
    exact sum_congr rfl fun u _ => by ring
  · have he := data_support C p Z x d i (C.F l) (by simp [Layout.F,Layout.D])
      (fun _ => by simp [Layout.F,Layout.E])
    simp [he,at_s,hn]
  · have hl : (V * Physical.kraus C p Z x) (C.F l) (C.D d i) = 0 := by
      simp [Matrix.mul_apply,h _ _ hf]
    simp [hl,left_s C p Z x (fun y hy => h y _ hy),fun u => h _ C.s (hn u)]

theorem trial_ideal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (d : Color) (i : I)
    (U : CMatrix I) (z : ℂ) (x : Option (Letter I)) (V : CMatrix T)
    (hv : Admissible C.s (rotate C d U + z • put C d i) V) :
    (z • outF C) * (switchOp (Physical.kraus C p Z x) V * ket ((0:Fin 2),C.D d i)) =
    (U * outE C d) * (switchOp (Physical.kraus C p Z x) V * ket ((1:Fin 2),C.s)) := by
  ext l ⟨⟩
  rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,outF,read_eval,ket_eval,
    Matrix.mul_assoc,Matrix.mul_apply]
  simpa [outE,read_eval,ket_eval] using rot_ideal C p Z x d i U z V hv l

end QuantumSwitch.Accuracy.Allocation.Test
