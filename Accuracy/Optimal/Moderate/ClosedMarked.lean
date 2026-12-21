import Accuracy.Optimal.Moderate.TerminalFactors
import Accuracy.Optimal.Moderate.ChainMarks

/-! # Identification of the closed term with the physical interference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {C : Protocol k n} {t s : Fin n}
  {X Y : Finset (Fin n)} {A B : Location k n}


variable [NeZero k]

def readings (C : Protocol k n) (p : ℝ) (A B : Location k n) : Readings k n :=
  readTape C (data C p A B) (pairMetrics B.slots A.G.Z B.G.Z)

theorem single_closed (C : Protocol k n) (p : ℝ) (A B : Location k n) (h : t ≠ s)
    (m l u : Pair k) :
    readings C p A B m u (update (update (emptyTape k n) s (some (plusB.entry u l)))
      t (some (plusA.entry l m))) =
      overlap (joinEntry (layout A B) t s m.1 l.1 u.1 (stripped C p A B 0 0))
        (joinEntry (layout A B) s t u.2 l.2 m.2 (stripped C p A B 1 0)) := by
  have hf : B.filters A = fun z => (layout A B z).liftMatrix := rfl
  rw [readings,readTape_raw,joinEntry,joinEntry,
    stripped_lift C p A B 0 0,stripped_lift C p A B 1 0,hf,
    pin_filter _ h,pin_filter _ h.symm,exchange_pin _ _ m u,exchange_act,
    observe_filters,pins_pair _ h]

omit [NeZero k] in
theorem swap_three {Z : Type} [AddCommMonoid Z] (f : Fin k → Fin k → Fin k → Z) :
    (∑ i, ∑ x, ∑ o, f i x o) = ∑ o, ∑ x, ∑ i, f i x o := by
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem close_physical (C : Protocol k n) (p : ℝ) (hd : Disjoint A.slots B.slots) :
    closeForm A.slots B.slots [] (readings C p A B) = closedValue C p A B := by
  rw [close_initial hd,closedValue,closed]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
  have h : t ≠ s := fun e => Finset.disjoint_left.mp hd ht (e ▸ hs)
  rw [contraction_pair]
  simp only [single_closed C p A B h]
  apply congrArg (((k:ℂ)⁻¹)^3 * ·)
  let f (i x o j y a : Fin k) := overlap
    (joinEntry (layout A B) t s i x o (stripped C p A B 0 0))
    (joinEntry (layout A B) s t j y a (stripped C p A B 1 0))
  refine (pair_triple (fun i x o a y j => f i x o j y a)).trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun o _ => (swap_three (f i x o)).symm

theorem exposed_visible (C : Protocol k n) (p : ℝ) (A B : Location k n) (i j : Pair k) :
    cross (physicalKraus C (fills p A B)) A.V B.V i j =
      readings C p A B i j (emptyTape k n) := by
  have he : cross (physicalKraus C (fills p A B)) A.V B.V i j =
      observe (unitEntry i) (unitEntry j) (stripped C p A B 0 0)
        (exchange C (stripped C p A B 1 0)) := by
    rw [stripped_packed,stripped_packed,packed_exchange,observe_packed]
    rfl
  rw [he,readings,readTape_raw,stripped_lift C p A B 0 0,stripped_lift C p A B 1 0,
    exchange_act,observe_filters]
  simp only [Location.filters,Geometry.gram_metric]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
