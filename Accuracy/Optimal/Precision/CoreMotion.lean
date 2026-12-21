import Accuracy.Optimal.Precision.ColumnMotion
import Accuracy.Optimal.Precision.PhysicalEntries

/-!
# The elementary visible derivatives of the two active channels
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

def dCoreA (l : Label K) (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (c d : Bit) (p : Pair k) : Active k K :=
  if l = A K then flashA G O F.VA c d p else 0

def dCoreB (l : Label K) (F : Frames k K) (c d : Bit) (p : Pair k) : Active k K :=
  match l with
  | none => rise F c d p
  | some (.inl b) =>
    if b = 1 then flashB F (payloadB k K) (every K) 1 c d p else 0
  | some (.inr a) => flashB F (payloadB k K) (fun j => j = a) 0 c d p

variable [NeZero k] (l : Label K) (c d : Bit) (p : Pair k)
  (e : Raw k) (y : Port k K) (u : Code k K)

theorem coreA_motion (G : Geometry k) (O : Angles k K) :
    Motion l c d p (fun w => coreA G O (frames w).VA e y u)
      (fun w => dCoreA l G O (frames w) c d p e y u)
      (fun w => dCoreA l G O (frames w) d c p.swap e y u) := by
  by_cases h : l = A K
  · subst l
    simp only [dCoreA,ite_true]
    rcases e with f|f
    · rcases u with ⟨a,b,i,x⟩
      fin_cases b
      · simp [coreA,darkA,emission,screen,flashA,flash,focus]
        exact Motion.const _ _ _ _ _
      · simp [coreA,darkA,emission,screen,flashA,flash,focus,atGroup,every,activeFrame]
        exact Motion.beam (A K) c d p a _ i y (fun j => payloadA G O (a,1,i,x) j f)
    · exact Motion.const _ _ _ _ _
  · simp only [dCoreA,ite_eq_right h,Pi.zero_apply,Matrix.zero_apply]
    refine Motion.still _ _ _ _ (cont_coreA G O e y u) ?_
    intro w V
    change coreA G O (update w l V (A K)) e y u = _
    rw [update_of_ne (Ne.symm h)]
    rfl

theorem coreB_motion_star (a : Tag K) (b i : Bit) (x : Fin k) :
    Motion l c d p (fun w => coreB (frames w) (.inr ()) y (a,b,i,x))
      (fun w => dCoreB l (frames w) c d p (.inr ()) y (a,b,i,x))
      (fun w => dCoreB l (frames w) d c p.swap (.inr ()) y (a,b,i,x)) := by
  rcases l with _|m
  · fin_cases b
    · simp [coreB,bright,dCoreB,rise]
      exact Motion.const _ _ _ _ _
    · simp only [coreB,bright,dCoreB,rise,Sum.elim_inr,Matrix.of_apply]
      exact ((Motion.axis (U K) c d p a 3 i x y).const_mul (bell 2)).congr
        (fun _ => by simp [frames,U,mul_ite,eq_comm])
        (fun _ => by simp [frames,U,mul_ite,eq_comm])
  · have he (w : World k K) (c d : Bit) (p : Pair k) :
        dCoreB (some m) (frames w) c d p (.inr ()) y (a,b,i,x) = 0 := by
      rcases m with m|m
      · fin_cases m <;> rfl
      · rfl
    simp only [he]
    refine Motion.still _ _ _ _ (cont_coreB _ _ _) ?_
    intro w V
    simp [coreB,frames,bright]

end World

end QuantumSwitch.Accuracy.Optimal.Precision
