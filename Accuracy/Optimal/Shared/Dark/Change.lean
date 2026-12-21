import Accuracy.Optimal.Shared.Dark.Row

/-! # The differentiated B block at any position of the circuit -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame
open Precision Precision.World

variable {k K n : ℕ} [NeZero k] [NeZero K]
  (G : Geometry k) (O : Angles k K) (w : World k K) (c d : Bit)

def base : Base (Device k K) (Env k K) n :=
  ⟨fills G O (World.frames w),fills_iso G O (World.frames w)⟩

def step (s : Fin n) (m : Pair k) : Box k K :=
  change (B K) G O (World.frames w) c d m s.val

theorem step_eq (s : Fin n) (m : Pair k) :
    step G O w c d s m =
      if s.val % 2 = 0 then 0 else dB (B K) (World.frames w) c d m := by
  rw [step,change,local_else _ _ _ _ _ _ _ (by simp [A,B]) (by simp [B,T])]

theorem step_motion (h : c ≠ d) (s : Fin n) (m : Pair k)
    (e : Env k K) (y x : Port k K) :
    Motion (B K) c d m (fun v => step G O v c d s m e y x)
      (fun _ => 0)
      (fun v => step G O v d d s (m.2,m.2) e y x) := by
  by_cases ht : s.val % 2 = 0
  · simp only [step_eq,ite_eq_left ht]
    exact Motion.const _ _ _ _ _
  simp only [step_eq,ite_eq_right ht]
  exact motion_entry c d m h e y x

theorem step_row (s : Fin n) :
    Bound (k : ℝ)⁻¹ (rowTable (T := Device k K) (step G O w c d s)) := by
  have he : step G O w c d s =
      if s.val % 2 = 0 then 0 else dB (B K) (World.frames w) c d := by
    funext m
    rw [step_eq]
    split <;> rfl
  rw [he]
  split
  · intro v
    have hz : rowTable (T := Device k K) (L := Pair k) (E := Env k K) 0 = 0 := rfl
    rw [hz,Matrix.zero_mulVec,weight_zero]
    exact mul_nonneg (by positivity) (weight_nonneg _)
  · exact table_bound _ _ _

theorem swap_row (s : Fin n) :
    Bound (k : ℝ)⁻¹
      (rowTable (T := Device k K) (fun m : Pair k => step G O w c d s m.swap)) :=
  (step_row G O w c d s).permute
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)

theorem step_blind (h : c ≠ d) (s : Fin n) (m : Pair k) :
    innerStep ((base G O w).family s) (step G O w c d s m) = 0 := by
  simp only [base,fills,step_eq]
  split
  · simp [innerStep]
  · exact answer_B_blind _ _ _ _ h

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
