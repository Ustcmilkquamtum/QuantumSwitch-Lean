import Accuracy.Allocation.Test.Leakage

/-! # The ideal responses to a data insertion on the spare input -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def put (C : Layout I T) (d : Color) (i : I) : CMatrix T :=
  Matrix.single (C.D d i) C.s 1

def decay (p : ℝ) : ℂ := Real.sqrt (1-p)

theorem decay_norm (hp : 0 ≤ p) : ‖decay p‖ ≤ 1 := by
  rw [decay,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (by linarith)

theorem at_data (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (d : Color) (i : I) :
    Physical.kraus C p Z x (C.D d i) (C.D d i) = decay p * noLoss x := by
  cases x with
  | none => simp [Physical.kraus,idle_D,noLoss,decay]
  | some x =>
    rw [Physical.kraus,erased,emit_D]
    simp [noLoss,Layout.D,Layout.E]

theorem at_idle (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (d : Color) (i : I) :
    Physical.kraus C p Z x C.s (C.D d i) = 0 :=
  data_support C p Z x d i C.s (by simp [Layout.D,Layout.s])
    (fun _ => by simp [Layout.E,Layout.s])

omit [Fintype I] [DecidableEq I] in
theorem ray_support {C : Layout I T} {d : Color} {i : I} {V : CMatrix T}
    (hv : Admissible C.s (put C d i) V) (y : T) (hy : y ≠ C.D d i) (hs : y ≠ C.s) :
    V y C.s = 0 := by
  rcases hv with rfl|rfl|h
  · simp [put,Ne.symm hy]
  · simp [hs]
  · exact h y _ hs

theorem ray_left (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) {d : Color} {i : I} {V : CMatrix T}
    (hv : Admissible C.s (put C d i) V) (y : T) :
    (Physical.kraus C p Z x * V) y C.s =
      (if y = C.s then noLoss x else 0) * V C.s C.s +
      Physical.kraus C p Z x y (C.D d i) * V (C.D d i) C.s := by
  have hn : C.s ≠ C.D d i := by simp [Layout.D,Layout.s]
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ C.s),at_s]
  congr 1
  rw [sum_eq_single (C.D d i)]
  · intro z hz hd
    rw [ray_support hv z hd (mem_erase.mp hz).1,mul_zero]
  · simp [Ne.symm hn]

def goodRay (C : Layout I T) (b : Fin 2) (d : Color) (i : I) (y : Fin 2 × T) :=
  y.1 = b ∧ (y.2 = C.D d i ∨ y.2 = C.s ∨ (b = 1 ∧ ∃ u, y.2 = C.E d u))

instance (C : Layout I T) (b : Fin 2) (d : Color) (i : I) (y : Fin 2 × T) :
    Decidable (goodRay C b d i y) := by unfold goodRay; infer_instance

theorem ray_ideal (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) {d : Color} {i : I} {V : CMatrix T}
    (hv : Admissible C.s (put C d i) V) (b : Fin 2) :
    mask (fun y => ¬ goodRay C b d i y) * (switchOp (Physical.kraus C p Z x) V *
      ket (b,C.s)) = 0 := by
  ext ⟨a,y⟩ ⟨⟩
  rw [mask_eval,ket_eval,switchOp_apply]
  split
  next h =>
    split
    next ha =>
      subst a
      have hd : y ≠ C.D d i := fun e => h ⟨rfl,.inl e⟩
      have hz : y ≠ C.s := fun e => h ⟨rfl,.inr (.inl e)⟩
      fin_cases b
      · simp [right_s,ray_support hv y hd hz]
      · have he : ∀ u, y ≠ C.E d u := fun u e => h ⟨rfl,.inr (.inr ⟨rfl,u,e⟩)⟩
        simp [ray_left C p Z x hv,hz,data_support C p Z x d i y hd he]
    · rfl
  · rfl

end QuantumSwitch.Accuracy.Allocation.Test
