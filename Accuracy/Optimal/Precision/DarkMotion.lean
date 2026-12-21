import Accuracy.Optimal.Precision.CoreMotion

/-!
# The non-star B derivatives at the two stages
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

namespace World

def darkLabel (a : Tag K) (b : Bit) := if b = 0 then T a else B K

variable (l : Label K) (c d : Bit) (p : Pair k)
  (r : Record k) (y : Port k K) (u : Code k K)

theorem dark_entry (w : World k K) :
    coreB (frames w) (.inl r) y u = coeff u.2.1 *
      (bell k * ∑ j, axis u.1 (stage u.2.1 2) (w (darkLabel u.1 u.2.1)) (atGroup u) j y *
        payloadB k K u j r) := by
  by_cases h : u.2.1 = 0 <;>
    simp [coreB,darkB,emission,screen,frames,darkLabel,h,T,B,atGroup]

theorem dark_change (w : World k K) :
    dCoreB l (frames w) c d p (.inl r) y u =
      if l = darkLabel u.1 u.2.1 then
        coeff u.2.1 * (if d = atGroup u then bell k *
          (axis u.1 (stage u.2.1 2) (w l) c p.1 y * payloadB k K u p.2 r) else 0)
      else 0 := by
  rcases u with ⟨a,b,i,x⟩
  rcases l with _ | (m|m)
  · fin_cases b <;> rfl
  · fin_cases m <;> fin_cases b <;>
      simp [dCoreB,flashB,flash,focus,every,darkLabel,frames,B,T,activeFrame,mul_ite]
  · by_cases ha : a = m
    · subst m
      fin_cases b <;>
        simp [dCoreB,flashB,flash,focus,darkLabel,frames,B,T,activeFrame,mul_ite]
    · fin_cases b <;>
        simp [dCoreB,flashB,flash,focus,darkLabel,B,T,ha,Ne.symm ha]

variable [NeZero k]

theorem coreB_motion (e : Raw k) :
    Motion l c d p (fun w => coreB (frames w) e y u)
      (fun w => dCoreB l (frames w) c d p e y u)
      (fun w => dCoreB l (frames w) d c p.swap e y u) := by
  cases e with
  | inr _ => exact coreB_motion_star l c d p y u.1 u.2.1 u.2.2.1 u.2.2.2
  | inl r =>
    by_cases h : l = darkLabel u.1 u.2.1
    · subst l
      simp only [dark_change,ite_true,dark_entry]
      exact (Motion.beam _ c d p u.1 _ _ _ (fun j => payloadB k K u j r)).const_mul _
    · simp only [dark_change,ite_eq_right h]
      refine Motion.still _ _ _ _ (cont_coreB _ _ _) ?_
      intro w V
      simp only [dark_entry,update_of_ne (Ne.symm h)]

end World

end QuantumSwitch.Accuracy.Optimal.Precision
