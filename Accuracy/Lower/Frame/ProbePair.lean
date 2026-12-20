import Accuracy.Lower.Frame.HistoryLift

/-!
# Two exposed matrix units and a raw history contraction

Pushing both private filters through the inner product gives the
ordinary metric in every untouched slot. In the resulting expression
the two input frames enter only through the raw amplitudes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {C : Protocol k n}

def observe (R O : CMatrix (Fin k)) (u v : State C) : ℂ :=
  overlap u (endOut C O (refMap C (Private k) R v))

theorem ref_part (P : CMatrix (Pair k)) (r : Pair k) (v : State C) :
    refMap C (Private k) (part P r) v =
      ∑ i, P i r • refMap C (Private k) (unitEntry i) v := by
  have h := congrArg (exchange C) (endOut_part P r (exchange C v))
  simpa only [map_sum,map_smul,exchange_endOut,exchange_exchange] using h

theorem observe_parts (P D : CMatrix (Pair k)) (r l : Pair k) (u v : State C) :
    observe (part P r) (part D l) u v =
      ∑ i, ∑ j, P i r * D j l * observe (unitEntry i) (unitEntry j) u v := by
  simp only [observe,ref_part,map_sum,map_smul,endOut_part,overlap_sum_right,overlap_smul_right,
    Finset.mul_sum,mul_assoc]

theorem observe_filters (M N : PrivateFactors k n) (R O : CMatrix (Fin k)) (u v : State C) :
    observe R O (act C M u) (act C N v) =
      observe R O u (act C (fun t => (M t)ᴴ * N t) v) := by
  rw [observe,observe,endOut, act_ref,act_out,act_adjoint,act_comp,
    act_ref,act_out]

theorem observe_unit (R O : Pair k) (v : State C) (e : History C) (p : Pair k) :
    endOut C (unitEntry O) (refMap C (Private k) (unitEntry R) v)
      (p.1,e.1,e.2,slot p.2) =
      if p = (R.1,O.1) then v (R.2,e.1,e.2,slot O.2) else 0 := by
  rcases R with ⟨a,b⟩
  rcases O with ⟨c,d⟩
  rcases p with ⟨i,j⟩
  rw [slot, endOut_apply]
  have he (s : Fin k) := ref_apply (C := C) (E := Private k) (unitEntry (a,b))
    v i (e.1,e.2,slot s)
  change (∑ s, unitEntry (c,d) j s *
      refMap C (Private k) (unitEntry (a,b)) v (i,e.1,e.2,slot s)) = _
  simp only [he]
  by_cases ha : i = a <;> by_cases hc : j = c <;>
    simp [unitEntry,ha,hc,Ne.symm,ite_mul]

theorem observe_left (R O : Pair k) (f : History C → Pair k → ℂ) (v : State C) :
    observe (unitEntry R) (unitEntry O) (packed C f) v =
      ∑ e, conj (f e (R.1,O.1)) * v (R.2,e.1,e.2,slot O.2) := by
  rw [observe, packed_left]
  apply Finset.sum_congr rfl
  intro e _
  have he (p : Pair k) := observe_unit R O v e p
  simp [he]

theorem observe_packed (R O : Pair k) (f g : History C → Pair k → ℂ) :
    observe (unitEntry R) (unitEntry O) (packed C f) (packed C g) =
      ∑ e, conj (f e (R.1,O.1)) * g e (R.2,O.2) := by
  rw [observe_left]
  apply Finset.sum_congr rfl
  intro e _
  rw [packed_slot g e (R.2,O.2)]

abbrev RawIndex (C : Protocol k n) := History C × (Fin n → Private k)

def coefficient (f g : History C → Pair k → ℂ) (R O : Pair k) (a : RawIndex C) : ℂ :=
  conj (f a.1 (R.1,O.1)) * g (a.2,a.1.2) (R.2,O.2)

theorem observe_kernel (R O : Pair k) (f g : History C → Pair k → ℂ) (M : PrivateFactors k n) :
    observe (unitEntry R) (unitEntry O) (packed C f) (act C M (packed C g)) =
      ∑ a, coefficient f g R O a * kernel M a.1.1 a.2 := by
  rw [observe_left]
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [act_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [packed_slot g (h,e.2) (R.2,O.2),coefficient]
  ring

end QuantumSwitch.Accuracy.Lower.Frame
