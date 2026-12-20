import Accuracy.Lower.Frame.Ends
import Accuracy.Lower.Frame.Output
import Accuracy.Lower.Frame.OrderedUnits

/-!
# The two ordered operators and their adjoints

Taking adjoints reverses the colour direction and transposes the
matrix-unit indices. It leaves the physical order unchanged because
one endpoint acts only on its private record.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}

abbrev State (C : Comb (Wire k) X Y n) := Space C (Private k) (Fin k) → ℂ

def SymmetricMask (I : Finset (Pair k)) : Prop := ∀ p, p ∈ I ↔ p.swap ∈ I

theorem sum_swap_mask {H : Type} [AddCommMonoid H] {I : Finset (Pair k)}
    (hI : SymmetricMask I) (f : Pair k → H) :
    ∑ p ∈ I, f p = ∑ p ∈ I, f p.swap := by
  apply Finset.sum_bij (fun p _ => p.swap)
  · exact fun p hp => (hI p).mp hp
  · intro p _ q _ h
    exact (Equiv.prodComm _ _).injective h
  · exact fun p hp => ⟨p.swap,(hI p).mp hp,rfl⟩
  · exact fun _ _ => rfl

theorem sum_swap_all {H : Type} [AddCommMonoid H] (f : Pair k → H) :
    ∑ p, f p = ∑ p : Pair k, f p.swap :=
  ((Equiv.prodComm _ _).sum_comp f).symm

namespace Location

def earlyEnd (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) :=
  if rev then endpoint P else withUnit (Fin k) l

def lateEnd (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) :=
  if rev then withUnit (Fin k) l else endpoint P

/-- False is L, true is L' in A.S5.2. -/
def L (C : Comb (Wire k) X Y n) (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) : State C →ₗ[ℂ] State C :=
  orderMap C B A c d I (earlyEnd rev P l) (lateEnd rev P l)

theorem L_apply (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) (v : State C) :
    L C B A c d I rev P l v =
      B.ordered A c d I (earlyEnd rev P l) (lateEnd rev P l) v := rfl

theorem L_out (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k) (M : CMatrix Y) (v : State C) :
    L C B A c d I rev P l (outMap C (Private k) (Fin k) M v) =
      outMap C (Private k) (Fin k) M (L C B A c d I rev P l v) := by
  simp only [L_apply, ordered, first, prior, map_sum, outMap_touch]

private theorem end_exchange (B A : Location k n) (c d : Bit)
    (rev : Bool) (P : CMatrix (Pair k)) (l p : Pair k) {s t : Fin n} (hst : s < t)
    (u : State C) :
    touch C s (B.G.endOp c d p (earlyEnd rev P l))ᴴ
      (touch C t (A.G.endOp c d p (lateEnd rev P l))ᴴ u) =
    touch C t (A.G.endOp d c p.swap (lateEnd rev (turn P) l.swap))
      (touch C s (B.G.endOp d c p.swap (earlyEnd rev (turn P) l.swap)) u) := by
  cases rev <;> simp only [earlyEnd, lateEnd, Bool.false_eq_true, ite_true, ite_false,
    Geometry.end_adjoint, withUnit_adjoint, endpoint_adjoint] <;>
      simp only [Geometry.end_unit]
  · exact recordOp_touch (ne_of_lt hst) (B.G.signal d c p.swap (unitEntry l.swap))
      (A.G.endOp d c p.swap (endpoint (turn P))) u
  · exact (recordOp_touch (ne_of_gt hst) (A.G.signal d c p.swap (unitEntry l.swap))
      (B.G.endOp d c p.swap (endpoint (turn P))) u).symm

theorem L_adjoint (B A : Location k n) (c d : Bit) {I : Finset (Pair k)}
    (hI : SymmetricMask I) (rev : Bool) (P : CMatrix (Pair k)) (l : Pair k)
    (u v : State C) :
    overlap u (L C B A c d I rev P l v) =
      overlap (L C B A d c I rev (turn P) l.swap u) v := by
  simp only [L_apply, expand, overlap_sum_right, overlap_sum_left, overlap_smul_right,
    overlap_smul_left, show conj (k : ℂ)⁻¹ = (k : ℂ)⁻¹ by simp]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s hs
  apply congrArg ((k : ℂ)⁻¹ * ·)
  conv => rhs; rw [sum_swap_mask hI]
  apply Finset.sum_congr rfl
  intro p _
  rw [touch_adjoint, touch_adjoint, end_exchange B A c d rev P l p (Finset.mem_filter.mp hs).2]

variable {b : Base (Wire k) (Private k) n} {B A : Location k n} {c d : Bit}
  {P : CMatrix (Pair k)} {v : State C}

theorem L_units [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (mask : Finset (Pair k))
    (rev : Bool) (hp : Bound 1 P) (hv : v ∈ sector C (Fin k) (b.before 0)) :
    ∑ l, weight (L C B A c d mask rev P l v) ≤
      1024 * (n : ℝ)^2 * (k : ℝ)⁻¹ * weight v := by
  have hd : Bound (k : ℝ)⁻¹ (side (endpoint P)) := leg_bound hp
  cases rev
  · refine (ordered_units hkn hB hA hBA hcd mask hd hv).trans ?_
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sq]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k from NeZero.one_le)))
  · exact ordered_units_rev hkn hB hA hBA hcd mask hd hv

end Location
end QuantumSwitch.Accuracy.Lower.Frame
