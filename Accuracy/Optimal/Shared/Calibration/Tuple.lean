import Accuracy.Optimal.Shared.Calibration.HaarMoment

/-! # Independent rotations and their two-copy coordinates -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

abbrev Orient (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) := Fin n → Frame T
abbrev draws (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ) :
    Measure (Orient T n) := Measure.pi fun _ => unitaryHaarMeasure
abbrev twins (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ) :
    Measure (Fin n → Pairs T) := Measure.pi fun _ => law T

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def prepend {X : Type} (x : X) (v : Fin n → X) : Fin (n+1) → X := Fin.cons x v

@[simp] theorem prepend_zero {X : Type} (x : X) (v : Fin n → X) : prepend x v 0 = x := rfl

@[simp] theorem prepend_succ {X : Type} (x : X) (v : Fin n → X) (i : Fin n) :
    prepend x v i.succ = v i := Fin.cons_succ _ _ _

@[fun_prop] theorem prepend_continuous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {g : Y → Fin n → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => prepend (f y) (g y)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i =>
    simp only [prepend_succ]
    exact (continuous_apply _).comp hg

def side {X : Type} (z : Fin n → X × X) : (Fin n → X) × (Fin n → X) :=
  (fun i => (z i).1,fun i => (z i).2)

@[fun_prop] theorem side_continuous {X : Type} [TopologicalSpace X] :
    Continuous (side (n:=n) (X:=X)) := by unfold side; fun_prop

theorem side_prepend {X : Type} (p : X × X) (z : Fin n → X × X) :
    side (prepend p z) = (prepend p.1 (side z).1,prepend p.2 (side z).2) := by
  ext i <;> cases i using Fin.cases <;> simp [side]

variable [Nonempty T]

theorem side_preserving :
    MeasurePreserving (side (X:=Frame T)) (twins T n) ((draws T n).prod (draws T n)) :=
  measurePreserving_arrowProdEquivProdArrow (Frame T) (Frame T) (Fin n)
    (fun _ => unitaryHaarMeasure) (fun _ => unitaryHaarMeasure)

theorem twins_integral (g : (Fin (n+1) → Pairs T) → ℝ) :
    (∫ z, g z ∂twins T (n+1)) =
      ∫ p : Pairs T × (Fin n → Pairs T), g (prepend p.1 p.2) ∂(law T).prod (twins T n) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => law T) 0).symm
  rw [← h.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,prepend]
  rfl

def Selective (f : Orient T n → ℝ) (B : ℝ) : Prop :=
  Continuous f ∧ ∀ (p : Orient T n) (i : Fin n),
    ∃ g : CMatrix T → ℝ, ContDiff ℝ 1 g ∧
      (∀ (V : Frame T) A, |fderiv ℝ g V.val A| ≤ B * hs A) ∧
      ∀ W : Frame T, g W.val = f (Function.update p i W)

omit [Nonempty T] in
theorem Selective.tail {f : Orient T (n+1) → ℝ} {B : ℝ}
    (h : Selective f B) (x : Frame T) : Selective (fun t => f (prepend x t)) B := by
  refine ⟨h.1.comp (prepend_continuous continuous_const continuous_id),fun p i => ?_⟩
  obtain ⟨g,hg,hl,he⟩ := h.2 (prepend x p) i.succ
  refine ⟨g,hg,hl,fun W => (he W).trans (congrArg f ?_)⟩
  funext j
  cases j using Fin.cases <;> simp [Function.update_apply]
  grind

omit [Nonempty T] in
theorem Selective.head {f : Orient T (n+1) → ℝ} {B : ℝ} (h : Selective f B)
    (p : Orient T n) :
    ∃ g : CMatrix T → ℝ, ContDiff ℝ 1 g ∧
      (∀ (V : Frame T) A, |fderiv ℝ g V.val A| ≤ B * hs A) ∧
      ∀ W : Frame T, g W.val = f (prepend W p) := by
  obtain ⟨g,hg,hl,he⟩ := h.2 (prepend 1 p) 0
  refine ⟨g,hg,hl,fun W => (he W).trans (congrArg f ?_)⟩
  funext j
  cases j using Fin.cases <;> simp

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
