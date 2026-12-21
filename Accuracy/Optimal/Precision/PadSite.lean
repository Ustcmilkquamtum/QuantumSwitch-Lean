import Accuracy.Optimal.Precision.PadBlank

/-! # Bell test after padding a failed site -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ} [NeZero k]

namespace Blank
open Shared

theorem site (b : Bit) (t : Fin q) (y z : Fin k) (u v : Tape k q) :
    atSite t (Matrix.single y z (1:ℂ)) (view b u) (view b v) *
      (if save b u = save b v then 1 else 0) =
    atSite t (EX b y z) u v + (if u = v ∧ u t = none ∧ y = 0 ∧ z = 0 then 1 else 0) := by
  rw [atSite_entry,atSite_entry]
  by_cases h : ∀ a, a ≠ t → u a = v a
  · have hx : ∀ a, a ≠ t → view b u a = view b v a :=
      fun a ha => congrArg (coordinate b) (h a ha)
    have hr : save b u = save b v ↔ aside b (u t) = aside b (v t) := by
      refine ⟨fun hh => congrFun hh t,fun hh => funext fun a => ?_⟩
      by_cases ht : a = t
      · subst a; exact hh
      exact congrArg (aside b) (h a ht)
    have hu : u = v ↔ u t = v t := by
      refine ⟨fun he => congrFun he t,fun he => funext fun a => ?_⟩
      by_cases ht : a = t
      · subst a; exact he
      exact h a ht
    rw [ite_eq_left hx,ite_eq_left h,mul_one,mul_one]
    simp only [hr,hu]
    exact record b y z (u t) (v t)
  have hu : u ≠ v := fun he => h fun a _ => congrFun he a
  rw [ite_eq_right h,mul_zero,ite_eq_right (show ¬(u = v ∧ u t = none ∧ y = 0 ∧ z = 0) from fun hh => hu hh.1),add_zero]
  by_cases hs : save b u = save b v
  · have hx : ¬ ∀ a, a ≠ t → view b u a = view b v a :=
      fun ht => h fun a ha => recover b (congrFun hs a) (ht a ha)
    rw [ite_eq_right hx,mul_zero,zero_mul]
  rw [ite_eq_right hs,mul_zero]

end Blank

end QuantumSwitch.Accuracy.Optimal.Precision
