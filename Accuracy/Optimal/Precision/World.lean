import Accuracy.Optimal.Precision.Response
import Accuracy.Lower.Frame.Joint

/-!
# The independent answer and link frames

Each answer frame is shared by the tags. Each link has a separate
coordinate. The product measure is only on this finite list.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open MeasureTheory

abbrev Label (K : ℕ) := Option (Bit ⊕ Tag K)
abbrev World (k K : ℕ) := Label K → Basis k

namespace World

def frames (x : World k K) : Frames k K where
  U := x none
  VA := x (some (.inl 0))
  VB := x (some (.inl 1))
  T a := x (some (.inr a))

def law (k K : ℕ) [NeZero k] : Measure (World k K) :=
  Measure.pi (fun _ => unitaryHaarMeasure)

instance (k K : ℕ) [NeZero k] : IsProbabilityMeasure (law k K) := by
  unfold law
  infer_instance

variable [NeZero k]

theorem cont_entry (a : Label K) (i j : Data k) :
    Continuous (fun x : World k K => (x a).val i j) :=
  (Haar.Regular.entry i j).continuous.comp (continuous_apply _)

theorem cont_axis (a : Tag K) (s : Fin 4) (l : Label K) (c : Bit) (i : Fin k)
    (y : Port k K) : Continuous (fun x : World k K => axis a s (x l) c i y) := by
  by_cases h : y.1 = a ∧ y.2.1 = s
  · simp only [axis,embed,ite_eq_left h]
    exact cont_entry _ _ _
  · simp only [axis,embed,ite_eq_right h]
    exact continuous_const

theorem cont_screen (l : Label K) (s : Fin 4) (u : Code k K) (i : Fin k)
    (y : Port k K) : Continuous (fun x : World k K => screen (frames x).T (x l) s u i y) := by
  by_cases h : u.2.1 = 0 <;> simp only [screen,h,ite_true,ite_false,frames] <;> exact cont_axis _ _ _ _ _ _

theorem cont_bright (u : Code k K) (y : Port k K) :
    Continuous (fun x : World k K => bright (frames x) u y) := by
  by_cases h : u.2.1 = 0
  · simp only [bright,ite_eq_left h]; exact continuous_const
  · simp only [bright,ite_eq_right h]; exact cont_axis _ _ _ _ _ _

theorem cont_coreB (e : Raw k) (y : Port k K) (u : Code k K) :
    Continuous (fun x : World k K => coreB (frames x) e y u) := by
  cases e with
  | inl i =>
    exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      (cont_screen (some (.inl 1)) 2 u a y).mul continuous_const))
  | inr _ => exact continuous_const.mul (cont_bright u y)

theorem cont_coreA (G : Geometry k) (O : Angles k K) (e : Raw k) (y : Port k K) (u : Code k K) :
    Continuous (fun x : World k K => coreA G O (frames x).VA e y u) := by
  cases e with
  | inl i =>
    refine continuous_const.mul (continuous_finsetSum _ fun a _ =>
      Continuous.mul ?_ continuous_const)
    by_cases h : u.2.1 = 0
    · simp only [screen,ite_eq_left h]; exact continuous_const
    · simp only [screen,ite_eq_right h]; exact cont_axis _ _ _ _ _ _
  | inr _ => exact continuous_const

theorem cont_twist (u v : Code k K) :
    Continuous (fun x : World k K => twist (frames x).T u v) := by
  by_cases h : u.1 = v.1 ∧ u.2.1 = v.2.1
  · by_cases h' : u.2.1 = 0
    · simp only [twist,controlled,Matrix.of_apply,ite_eq_left h,ite_eq_left h']
      exact continuous_const
    · simp only [twist,controlled,Matrix.of_apply,ite_eq_left h,ite_eq_right h',
        Matrix.conjTranspose_apply,frames]
      exact (cont_entry _ _ _).star
  · simp only [twist,controlled,Matrix.of_apply,ite_eq_right h]
    exact continuous_const

end World

end QuantumSwitch.Accuracy.Optimal.Precision
