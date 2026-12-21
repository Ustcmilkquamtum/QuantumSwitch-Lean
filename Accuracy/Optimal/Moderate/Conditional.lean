import Accuracy.Optimal.Moderate.ReadAverage

/-!
# Counting or symmetrizing the same eligible records

The statistic without a projection is the binomial moment of the
number of eligible records. The two projected statistics give tails
for the second coordinate alone and for the entire pair.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  [DecidableEq (Space C (Private k) (Fin k))]
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

variable {G : Type} [Fintype G] [DecidableEq G]

def statistic (H : Option Bool) (I : Finset (Fin n)) (u : Table n k G) : ℝ :=
  match H with
  | none => weight u
  | some whole => weight (averaging whole I u)

def costs (H : Option Bool) (k : ℕ) (v : ℝ) (r : ℕ) : ℝ :=
  match H with
  | none => v
  | some _ => symFactors k v r

theorem costs_nonneg (H : Option Bool) (k : ℕ) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) :
    0 ≤ costs H k v r := by
  cases H
  · exact hv
  · exact symFactors_nonneg hv k r

def moments (H : Option Bool) (I : Finset (Fin n)) (r : ℕ) (u : Table n k G) : ℝ :=
  ∑ J ∈ I.powersetCard r, statistic H J u

omit [NeZero k] in
theorem moments_count (I : Finset (Fin n)) (r : ℕ) (u : Table n k G) :
    moments none I r u = (I.card.choose r : ℝ) * weight u := by
  simp [moments,statistic,Finset.card_powersetCard]

omit [NeZero k] in
theorem moments_zero (H : Option Bool) (I : Finset (Fin n)) (u : Table n k G) :
    moments H I 0 u = weight u := by
  cases H with
  | none => simp [moments_count]
  | some whole => exact symMass_zero whole I u

variable {M : Machine k n} {z : M.Config} {I : Finset (Fin n)}
    {u : Batch C (M.Memory z)}

namespace Machine

abbrev Branch (M : Machine k n) (z : M.Config) (s : Fin n) :=
  Σ f : Flag, M.Outcome z s f

def result (C : Comb (Wire k) X Y n) (D : Geometry k) (u : Batch C (M.Memory z))
    (j : M.Branch z s) : Batch C (M.Memory (M.next z s j.1 j.2)) :=
  stageX s (M.op z s j.1 j.2) (readSlot C s D j.1 u)

theorem keep_stat (hs : s ∉ I) (H : Option Bool) (D : Geometry k) (u : Batch C (M.Memory z)) :
    ∑ j : M.Branch z s, statistic H I (result C D u j) ≤ statistic H I u := by
  rw [Fintype.sum_sigma]
  cases H with
  | none =>
    simp only [statistic,result]
    refine le_trans ?_ (readMass_le s u)
    rw [← readSlot_sum s D]
    exact Finset.sum_le_sum fun f _ => stageX_total s (M.op z s f) (M.op_bound z s f) (readSlot C s D f u)
  | some whole => exact retained_average (M := M) (z := z) hs whole D u

theorem new_stat (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) (H : Option Bool) (hs : s ∉ I) :
    (∑ j : M.Branch z s, if M.tagEvent (true,.inl d) z s j.1 j.2 then
        statistic H (insert s I) (result C D u j) else 0) ≤
      costs H k (rate p d / 4) I.card * statistic H I u := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem (true,.inl d) (Finset.mem_univ _)]
  · simp only [tagEvent,decide_true,ite_true]
    cases H with
    | none => exact fresh_count (M := M) (z := z) hp hb hu d
    | some whole => exact fresh_average (M := M) (z := z) hp hb hu d whole hs
  · intro f _ hf
    simp [tagEvent,hf]

theorem conditional (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) (H : Option Bool) (hs : s ∉ I) (r : ℕ) :
    ∑ j : M.Branch z s, moments H
      (submit (M.tagEvent (true,.inl d) z s j.1 j.2) s I) (r+1) (result C D u j) ≤
      moments H I (r+1) u + costs H k (rate p d / 4) r * moments H I r u := by
  refine subsets_step hs r (fun j : M.Branch z s => M.tagEvent (true,.inl d) z s j.1 j.2)
    (fun j J => statistic H J (result C D u j)) (fun J => statistic H J u) _ ?_ ?_
  · exact fun J hJ => keep_stat (M := M) (z := z) (fun hj => hs (hJ hj)) H D u
  · intro J hJ hr
    rw [← hr]
    exact new_stat (M := M) (z := z) hp hb hu d H (fun hj => hs (hJ hj))

end Machine


end QuantumSwitch.Accuracy.Optimal.Moderate
