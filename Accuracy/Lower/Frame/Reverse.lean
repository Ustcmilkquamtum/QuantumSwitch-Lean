import Accuracy.Lower.Frame.Correlation
import Accuracy.Lower.Frame.EndExpansion

/-!
# Exchanging the reference and the returned leg

The mark carrying the compressed output at one end of the ordered
pair carries the reference after this exchange. The private marks
remain at the same two physical occurrences.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {C : Protocol k n}

namespace Location

def entryTerm (C : Protocol k n) (B A : Location k n) (c d : Bit) (rev : Bool)
    (P D : CMatrix (Pair k)) (s t : Fin n) (p l r : Pair k) (v : State C) : State C :=
  endOut C (part D l) (refMap C (Private k) (part P r)
    (recordOp C (Fin k) t (A.G.signal c d p (unitEntry (if rev then l else r)))
      (recordOp C (Fin k) s (B.G.signal c d p (unitEntry (if rev then r else l))) v)))

theorem entry_exchange (B A : Location k n) (c d : Bit)
    (P D : CMatrix (Pair k)) (s t : Fin n) (p l r : Pair k) (v : State C) :
    exchange C (entryTerm C B A c d false P D s t p l r v) =
      entryTerm C B A c d true D P s t p r l (exchange C v) := by
  rw [entryTerm, entryTerm, exchange_endOut, exchange_ref, exchange_record, exchange_record,
    endOut_ref]
  rfl

theorem fixed_end (B A : Location k n) (c d : Bit) (rev : Bool)
    (P D : CMatrix (Pair k)) (s t : Fin n) (p l : Pair k) (v : State C) :
    endOut C (part D l)
      (touch C t (A.G.endOp c d p (lateEnd rev P l))
        (touch C s (B.G.endOp c d p (earlyEnd rev P l)) v)) =
      (k : ℂ)⁻¹ • ∑ r, entryTerm C B A c d rev P D s t p l r v := by
  cases rev
  · change endOut C _ (touch C t (A.G.endOp c d p (endpoint P))
      (touch C s (B.G.endOp c d p (withUnit (Fin k) l)) v)) = _
    rw [touch_unit, touch_end, map_smul, map_sum]
    rfl
  · change endOut C _ (touch C t (A.G.endOp c d p (withUnit (Fin k) l))
      (touch C s (B.G.endOp c d p (endpoint P)) v)) = _
    rw [touch_unit, touch_end, map_smul, map_sum, map_smul, map_sum]
    apply congrArg ((k : ℂ)⁻¹ • ·)
    apply Finset.sum_congr rfl
    intro r _
    rw [← ref_record]
    rfl

theorem correlation_expand (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (P D : CMatrix (Pair k)) (v : State C) :
    correlation C B A c d I rev P D v =
      (k : ℂ)⁻¹ • ∑ t ∈ A.slots, ∑ s ∈ B.slots with s < t,
        (k : ℂ)⁻¹ • ∑ p ∈ I, (k : ℂ)⁻¹ • ∑ l, ∑ r, entryTerm C B A c d rev P D s t p l r v := by
  simp only [correlation_apply, L_apply, expand, map_sum, map_smul, fixed_end]
  apply congrArg ((k : ℂ)⁻¹ • ·)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.smul_sum, Finset.sum_comm]
  apply congrArg ((k : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.smul_sum]

theorem correlation_exchange (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) (v : State C) :
    exchange C (correlation C B A c d I false P D v) =
      correlation C B A c d I true D P (exchange C v) := by
  simp only [correlation_expand, map_smul, map_sum, entry_exchange]
  apply congrArg ((k : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg ((k : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
