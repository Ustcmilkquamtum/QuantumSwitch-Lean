import Accuracy.Lower.Frame.MotionStart
import Accuracy.Lower.Frame.MotionEnd
import Accuracy.Lower.Frame.Orders

/-!
# The product-rule vector sorted by last occurrence

The total vector is a sum of four vectors. No norm or orthogonality
assumption is used to sort the terms. The differentiated occurrence
may be last, strictly between the transfers, strictly before both, or
equal to the earlier transfer.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}

def finishPairs (C : Comb (Wire k) X Y n) (B A : Location k n) (c d : Bit)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (w : Fin n → Space C (Private k) (Block k R) → ℂ) : Space C (Private k) S → ℂ :=
  ∑ t ∈ A.slots, touch C t (A.G.closing c d D) (prior B.slots w t)

namespace Motion

variable (m : Motion b B c d P v)

/-- The horizontal variation of the output in one direction. -/
def direction (l : Pair k) : Space C (Private k) R → ℂ := ∑ u ∈ B.slots, m.resp u l

/-- Ordered transfers applied to all directions, contracted inside the norm. -/
def total (A : Location k n) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) : Space C (Private k) S → ℂ :=
  (k : ℂ)⁻¹ • ∑ l, B.ordered A c d mask (withUnit R l) D (m.direction l)

/-- The derivative acts at u, the earlier transfer at s. -/
def pair (mask : Finset (Pair k)) (u s : Fin n) : Space C (Private k) (Block k R) → ℂ :=
  touch C s (B.G.opening c d mask (collect k R)) (gather (m.resp u))

theorem pair_prefix (mask : Finset (Pair k)) (u t : Fin n) :
    prior B.slots (m.pair mask u) t =
      (k : ℂ)⁻¹ • ∑ l, prior B.slots (B.first c d mask (withUnit R l) (m.resp u l)) t := by
  simp only [prior, pair, Geometry.opening_collect, ← Finset.smul_sum, Location.first]
  rw [Finset.sum_comm]

theorem pair_early (mask : Finset (Pair k)) (s : Fin n) :
    prior B.slots (fun u => m.pair mask u s) s = m.early mask s := by
  simp only [pair, early, prior, map_sum]

theorem pair_middle (mask : Finset (Pair k)) (u : Fin n) :
    prior B.slots (m.pair mask u) u = m.middle mask u :=
  m.pair_prefix mask u u

theorem pair_final (A : Location k n) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (u : Fin n) :
    prior A.slots (fun t => touch C t (A.G.closing c d D) (prior B.slots (m.pair mask u) t)) u =
      m.finalChange A mask D u := by
  simp only [prior, finalChange, Location.ordered, Location.cut]
  simp only [pair, Geometry.opening_collect, ← Finset.smul_sum, Location.first,
    map_smul, map_sum]
  rw [Finset.sum_comm]
  apply congrArg (fun z => (k : ℂ)⁻¹ • z)
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]

theorem total_pairs (A : Location k n) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) :
    m.total A mask D = ∑ t ∈ A.slots, ∑ u ∈ B.slots,
      touch C t (A.G.closing c d D) (prior B.slots (m.pair mask u) t) := by
  simp only [total, Location.ordered, direction, pair_prefix, map_smul, map_sum,
    ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [prior, Location.first, map_sum]
  rw [Finset.sum_comm]

theorem total_eq (hBA : Disjoint B.slots A.slots) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) :
    m.total A mask D = (∑ u ∈ B.slots, m.finalChange A mask D u) +
      finishPairs C B A c d D (m.middle mask) + finishPairs C B A c d D (m.early mask) +
      finishPairs C B A c d D (m.same mask) := by
  rw [total_pairs]
  have he := prior_sort hBA (fun t => (touch C t (A.G.closing c d D)).toAddMonoidHom)
    (m.pair mask)
  simp only [LinearMap.toAddMonoidHom_coe, pair_final, pair_middle, pair_early] at he
  exact he

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
