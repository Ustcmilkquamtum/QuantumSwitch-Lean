import Accuracy.Allocation.Test.Agreement
import Accuracy.Allocation.Test.HaarXBasic

/-! # Insertion of an arbitrary unit vector at the selected query -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def insertKet (C : Layout I T) (d : Color) (x : Ket I) : CMatrix T :=
  ∑ i, x i () • put C d i

omit [Fintype I] [DecidableEq I] in
theorem D_inj (C : Layout I T) (d : Color) : Function.Injective (C.D d) :=
  fun _ _ h => ((data_inj C _ _ _ _).mp h).2

theorem D_read (C : Layout I T) (d : Color) :
    ‖read (fun i => ((0:Fin 2),C.D d i))‖ ≤ 1 :=
  read_norm fun _ _ h => D_inj C d (congrArg Prod.snd h)

theorem insert_norm (C : Layout I T) (d : Color) {x : Ket I} (hx : ‖x‖ ≤ 1) :
    ‖insertKet C d x‖ ≤ 1 := by
  have he : insertKet C d x = (read (C.D d))ᴴ * x * Matrix.single () C.s (1:ℂ) := by
    ext a b
    by_cases h : b = C.s <;> simp [h,insertKet,put,read,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,
      Matrix.one_apply,ite_mul,eq_comm]
  rw [he]
  refine (TwoSided.right_contraction (single_norm _ _) _).trans
    ((TwoSided.right_contraction hx _).trans ?_)
  rw [l2_opNorm_conjTranspose]
  exact read_norm (D_inj C d)

omit [DecidableEq I] in
theorem insert_eval (C : Layout I T) (d : Color) (x : Ket I) (i : I) :
    insertKet C d x (C.D d i) C.s = x i () := by
  classical
  simp [insertKet,Matrix.sum_apply,put,Matrix.single_apply,data_inj]

def measured (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (v : Σ j, H.P I j) :
    CMatrix I := Matrix.of fun l i => amp C Q 0 d i v.1 v.2 (0,C.D d l)

omit [DecidableEq I] in
theorem measured_eval (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (j : H.J) (w : H.P I j) (x : Ket I) :
    read (fun i => ((0:Fin 2),C.D d i)) * (Q j w (insertKet C d x) * ket ((0:Fin 2),C.s)) =
      measured C Q d ⟨j,w⟩ * x := by
  ext i ⟨⟩
  rw [read_eval,ket_eval,insertKet,map_sum,Matrix.sum_apply]
  simp [measured,Matrix.mul_apply,amp,mul_comm]

theorem insert_ideal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (d : Color)
    (x : Ket I) {P : CMatrix I} (hx : P * x = 0) (l : Option (Letter I)) (V : CMatrix T)
    (hv : Admissible C.s (insertKet C d x) V) :
    (P * read (fun i => ((0:Fin 2),C.D d i))) *
      (switchOp (Physical.kraus C p Z l) V * ket ((0:Fin 2),C.s)) = 0 := by
  rw [Matrix.mul_assoc]
  let R := read (fun i => ((0:Fin 2),C.D d i))
  rcases hv with rfl|hv
  · have h : R * (switchOp (Physical.kraus C p Z l) (insertKet C d x) *
        ket ((0:Fin 2),C.s)) = noLoss l • x := by
      ext i ⟨⟩
      dsimp only [R]
      rw [read_eval,ket_eval]
      simp [right_s,insert_eval,mul_comm]
    rw [h,Matrix.mul_smul,hx,smul_zero]
  · have h : R * (switchOp (Physical.kraus C p Z l) V * ket ((0:Fin 2),C.s)) = 0 := by
      ext i ⟨⟩
      dsimp only [R]
      rw [read_eval,ket_eval]
      have hn : C.D d i ≠ C.s := by simp [Layout.s,Layout.D]
      have hz : V (C.D d i) C.s = 0 := by
        rcases hv with rfl|hv
        · simp [hn]
        · exact hv _ _ hn
      simp [right_s,hz]
    rw [h,Matrix.mul_zero]

end QuantumSwitch.Accuracy.Allocation.Test
