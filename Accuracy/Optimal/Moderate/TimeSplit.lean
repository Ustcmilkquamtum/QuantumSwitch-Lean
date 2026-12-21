import Accuracy.Optimal.Moderate.OpenEnd

/-! # Splitting a square sum by the order of its two second-stage calls -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

theorem square_time {Z : Type*} [AddCommMonoid Z] (J : Finset (Fin n)) (f : Fin n → Fin n → Z) :
    ∑ s ∈ J, ∑ r ∈ J, f s r =
      (∑ r ∈ J, ∑ s ∈ prior J r, f s r) +
      (∑ s ∈ J, ∑ r ∈ prior J s, f s r) + ∑ s ∈ J, f s s := by
  have he (s : Fin n) (hs : s ∈ J) : f s s = ∑ r ∈ J, if s = r then f s r else 0 := by
    simp [hs]
  conv => rhs; arg 2; rw [Finset.sum_congr rfl he]
  simp only [prior,Finset.sum_filter]
  conv => rhs; arg 1; arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rcases lt_trichotomy s r with h|h|h
  · simp [h,not_lt.mpr h.le,h.ne]
  · simp [h]
  · simp [h,not_lt.mpr h.le,h.ne']

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

def changeLast (J : Finset (Fin n)) (V : Fin n → Pair k → Flow M C)
    (r : Fin n) (l : Pair k) : Flow M C :=
  ∑ q, T.openEnd (prior J r) l q (V r q)

def markLast (J : Finset (Fin n)) (V : Fin n → Pair k → Flow M C)
    (s : Fin n) (l : Pair k) : Flow M C :=
  ∑ q, T.edge s l q (∑ r ∈ prior J s, V r q)

def coincident (V : Fin n → Pair k → Flow M C) (s : Fin n) (l : Pair k) : Flow M C :=
  ∑ q, T.edge s l q (V s q)

def entries (J : Finset (Fin n)) (V : Fin n → Pair k → Flow M C) (l : Pair k) : Flow M C :=
  ∑ q, T.openEnd J l q (∑ r ∈ J, V r q)

theorem entries_split (J : Finset (Fin n)) (V : Fin n → Pair k → Flow M C)
    (l : Pair k) :
    T.entries J V l =
      (∑ r ∈ J, T.changeLast J V r l) +
      (∑ s ∈ J, T.markLast J V s l) + ∑ s ∈ J, T.coincident V s l := by
  have he (q : Pair k) :
      T.openEnd J l q (∑ r ∈ J, V r q) =
        (∑ r ∈ J, T.openEnd (prior J r) l q (V r q)) +
        (∑ s ∈ J, T.edge s l q (∑ r ∈ prior J s, V r q)) + ∑ s ∈ J, T.edge s l q (V s q) := by
    simp only [open_apply,map_sum]
    rw [Finset.sum_comm]
    exact square_time J (fun s r => T.edge s l q (V r q))
  simp only [entries,he,Finset.sum_add_distrib,changeLast,markLast,coincident]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Pair k))) (t := J)]

theorem entries_prior (J : Finset (Fin n)) (V : Fin n → Pair k → Flow M C)
    (t : Fin n) (l : Pair k) :
    T.entries (prior J t) V l =
      (∑ r ∈ prior J t, T.changeLast J V r l) +
      (∑ s ∈ prior J t, T.markLast J V s l) + ∑ s ∈ prior J t, T.coincident V s l := by
  rw [entries_split]
  congr 2
  · exact Finset.sum_congr rfl fun r h => by rw [changeLast,prior_prior (mem_prior.mp h).2]; rfl
  · exact Finset.sum_congr rfl fun s h => by rw [markLast,prior_prior (mem_prior.mp h).2]; rfl

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
