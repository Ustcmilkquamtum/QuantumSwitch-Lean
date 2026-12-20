import Accuracy.Lower.Past.Slice
import Paper.Lower.Reverse.Tests

/-!
# Packing a fixed flag pattern for the three Bell tests
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Site Wave stored half ref target)

variable {k n : ℕ} (C : Protocol k n)

def layout : Pattern n × ((Site n → Fin k) × C.env) ≃ RecordSpace C where
  toFun z := ((fun i => (z.1 i,z.2.1 (stored i),z.2.1 (half i)),z.2.2),z.2.1 ref,z.2.1 target)
  invFun z := (pattern z.1.1,Sum.elim (fun
    | none => z.2.1
    | some i => (z.1.1 i).2.1) (fun
    | none => z.2.2
    | some i => (z.1.1 i).2.2),z.1.2)
  left_inv z := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    rcases i with (_ | i) | (_ | i) <;> rfl
  right_inv _ := rfl

def wave (ω : Pattern n) (v : Rare.Vector C) : Wave n (Fin k) C.env :=
  fun t => v (layout C (ω,t))

theorem wave_apply (ω : Pattern n) (v : Rare.Vector C)
    (w : Site n → Fin k) (l : C.env) :
    wave C ω v (w,l) = v ((fun i => (ω i,w (stored i),w (half i)),l),w ref,w target) :=
  rfl

theorem wave_weight (v : Rare.Vector C) :
    ∑ ω, weight (wave C ω v) = weight v := by
  conv_rhs => rw [weight,← (layout C).sum_comp,Fintype.sum_prod_type]
  rfl

theorem wave_overlap (v w : Rare.Vector C) :
    ∑ ω, overlap (wave C ω v) (wave C ω w) = overlap v w := by
  conv_rhs => rw [overlap,← (layout C).sum_comp,Fintype.sum_prod_type]
  rfl

theorem wave_trim (ω : Pattern n) (v : Rare.Vector C) (m : ℕ) :
    wave C ω (trim C m v) = if count ω ≤ m then wave C ω v else 0 := by
  funext ⟨w,l⟩
  by_cases h : count ω ≤ m
  · rw [ite_eq_left h]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    exact ite_eq_right h

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
