import Accuracy.Optimal.Precision.Capture
import Accuracy.Lower.Frame.Rows

/-! # A physical derivative in the non-star B sector -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame Precision Precision.World

variable {k K : ℕ}

abbrev held (d : Bit) (x : Port k K) := x.2.1 = 1 ∧ x.2.2.1 = d

def history (d : Bit) (j : Fin k) (x : Port k K) : Env k K :=
  (none,.inl (d,x.2.2.2,j))

def factor (k : ℕ) : ℂ := bell 2 * bell k

variable [NeZero k] [NeZero K] (w : World k K) (c d : Bit) (m : Pair k)

theorem entry (e : Env k K) (y x : Port k K) :
    dB (B K) (World.frames w) c d m e y x =
      if held d x ∧ e = history d m.2 x then
        factor k * Precision.axis x.1 2 (w (B K)) c m.1 y else 0 := by
  rw [dB,install,Matrix.mul_one,retract_mul]
  rcases x with ⟨a,s,b,r⟩
  rcases e with ⟨f,q⟩
  fin_cases s
  all_goals rcases q with q|q
  all_goals simp [dCoreB,flashB,flash,held,history,focus,point,flag,atGroup,every,coeff,B,
    payloadB,xy,activeFrame,stage,World.frames,factor,ket,mul_ite,mul_assoc]
  all_goals split_ifs <;> simp_all

theorem motion_entry (h : c ≠ d) (e : Env k K) (y x : Port k K) :
    Motion (B K) c d m (fun v => dB (B K) (World.frames v) c d m e y x)
      (fun _ => 0)
      (fun v => dB (B K) (World.frames v) d d (m.2,m.2) e y x) := by
  by_cases hx : held d x ∧ e = history d m.2 x
  · simp only [entry,ite_eq_left hx]
    refine ((Motion.axis (B K) c d m x.1 2 c m.1 y).const_mul (factor k)).congr ?_ ?_
    · intro v
      simp [Ne.symm h]
    · intro v
      simp
  simp only [entry,ite_eq_right hx]
  exact Motion.const _ _ _ _ _

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
