import Accuracy.Optimal.Moderate.Timing
import Accuracy.Optimal.Moderate.TangentRow
import Accuracy.Lower.Frame.PhysicalD

/-! # Actual physical derivatives as matched changes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {U : Pair k → Flow M C}

def bent (C : Protocol k n) (b j c d : Bit) (s : Fin n) (l : Pair k) : State C :=
  trajectory C (update T.b.family s (tangent (T.D s) T.p (T.place.V s) c d l)) b j

def response (C : Protocol k n) (b j c d : Bit) (s : Fin n) (l : Pair k) : Flow M C :=
  Flow.base M (T.bent C b j c d s l)

def varied (C : Protocol k n) (b j c d : Bit) (s : Fin n) (l : Pair k) : State C :=
  trajectory C (update T.b.family s (rawSlope (T.D s) T.p (T.place.V s) c d l)) b j

theorem bent_eq (C : Protocol k n) (b j c d : Bit) (s : Fin n) (l : Pair k) :
    T.bent C b j c d s l = ∑ r, traceless k r l • T.varied C b j c d s r := by
  funext ⟨i,h,z,y⟩
  have ht (U : Oracle k) : trajectory C (update T.b.family s U) b j (i,h,z,y) =
      bell k * slotMap C (fun t => T.b.family t (h t)) s z (U (h s)) y (b,0,j,i) := by
    rw [trajectory_apply C _ _ _ i h z y, lines_update]
  simp only [bent,varied,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ht,
    tangent,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def change (C : Protocol k n) (b j c d : Bit) (s : Fin n) :
    T.Change s (Flow.base M (T.place.input C b j)) (T.response C b j c d s) where
  oracle := tangent (T.D s) T.p (T.place.V s) c d
  step _ := Matched.base M T.D (trajectory_step C T.b b j s _)
  zero _ := tangent_zero _ T.hp _ _ _ _
  row := tangent_row _ T.hp _ _ _
  early t ht l := by
    apply Matched.ordinary
    exact sector_mono (fun _ h i hi => h.1 i (Nat.le_trans ht hi))
      (replacement_last (trajectory_step C T.b b j s _) (tangent_zero _ T.hp _ _ _ l))
  cost l a := by
    apply (T.start C _ a).mono
    have h := row_single (l := l) (tangent_row (T.D s) T.hp (T.place.V s) c d)
      (trajectory_step C T.b b j s _)
    rw [trajectory_weight C T.b, mul_one] at h
    exact h.trans ((div_le_one (by exact_mod_cast NeZero.pos k : (0 : ℝ) < k)).mpr
      (T.hp'.trans (by exact_mod_cast NeZero.one_le (n := k))))

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
