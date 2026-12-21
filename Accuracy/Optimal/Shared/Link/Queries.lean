import Accuracy.Optimal.Precision.PhysicalEntries
import Accuracy.Optimal.Precision.ColumnMotion
import Accuracy.Optimal.Shared.Mixed

/-! # One occurrence of a physical box has link degree at most one -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision Precision.World

variable {k K n : ℕ} (w : World k K) (a : Tag K)

theorem entry (l : Label K) (i j : Data k) :
    Mixed 1 (fun V : Basis k => (update w (T a) V l).val i j) := by
  by_cases h : l = T a
  · subst l
    simp only [update_self]
    exact Mixed.entry _ _
  simp only [update_of_ne h]
  exact Mixed.const _ _

theorem axis_entry (b : Tag K) (s : Fin 4) (l : Label K) (c : Bit) (i : Fin k)
    (y : Port k K) :
    Mixed 1 (fun V : Basis k => Precision.axis b s (update w (T a) V l) c i y) := by
  by_cases h : y.1 = b ∧ y.2.1 = s
  · simp only [Precision.axis,embed,ite_eq_left h]
    exact entry _ _ _ _ _
  simp only [Precision.axis,embed,ite_eq_right h]
  exact Mixed.const _ _

theorem screen_entry (l : Label K) (s : Fin 4) (u : Code k K) (i : Fin k)
    (y : Port k K) :
    Mixed 1 (fun V : Basis k =>
      screen (frames (update w (T a) V)).T (update w (T a) V l) s u i y) := by
  by_cases h : u.2.1 = 0 <;> simp only [screen,h,ite_true,ite_false,frames] <;>
    exact axis_entry _ _ _ _ _ _ _ _

theorem bright_entry (u : Code k K) (y : Port k K) :
    Mixed 1 (fun V : Basis k => bright (frames (update w (T a) V)) u y) := by
  by_cases h : u.2.1 = 0
  · simp only [bright,ite_eq_left h]
    exact Mixed.const _ _
  simp only [bright,ite_eq_right h]
  exact axis_entry _ _ _ _ _ _ _ _

theorem coreB_entry (e : Raw k) (y : Port k K) (u : Code k K) :
    Mixed 1 (fun V : Basis k => coreB (frames (update w (T a) V)) e y u) := by
  cases e with
  | inl i =>
    exact ((Mixed.sum Finset.univ fun b _ =>
      (screen_entry w a (some (.inl 1)) 2 u b y).mul_const (payloadB k K u b i)).scale
        (bell k)).scale (coeff u.2.1)
  | inr _ => exact (bright_entry w a u y).scale (bell 2)

theorem twist_entry (u v : Code k K) :
    Mixed 1 (fun V : Basis k => twist (frames (update w (T a) V)).T u v) := by
  by_cases h : u.1 = v.1 ∧ u.2.1 = v.2.1
  · by_cases h' : u.2.1 = 0
    · simp only [twist,controlled,Matrix.of_apply,ite_eq_left h,ite_eq_left h']
      exact Mixed.const _ _
    simp only [twist,controlled,Matrix.of_apply,ite_eq_left h,ite_eq_right h',
      Matrix.conjTranspose_apply,frames]
    exact (entry _ _ _ _ _).conj
  simp only [twist,controlled,Matrix.of_apply,ite_eq_right h]
  exact Mixed.const _ _

theorem fills_entry [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
    (s : Fin n) (e : Env k K) (y z : Port k K) :
    Mixed 1 (fun V : Basis k => fills G O (frames (update w (T a) V)) s e y z) := by
  by_cases hs : s.val % 2 = 0
  · have he (V : Basis k) : (frames (update w (T a) V)).VA = (frames w).VA := by
      simp [frames,T]
    simp only [fills,ite_eq_left hs,boxA,install,Matrix.mul_apply,he]
    exact Mixed.sum _ fun u _ => (Mixed.sum _ fun v _ =>
      (twist_entry w a v u).scale _).mul_const _
  simp only [fills,ite_eq_right hs,boxB,install,Matrix.mul_one,Matrix.mul_apply]
  exact Mixed.sum _ fun u _ => (coreB_entry w a _ _ u).mul_const _

end QuantumSwitch.Accuracy.Optimal.Shared.Link
