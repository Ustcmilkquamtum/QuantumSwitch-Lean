import Accuracy.Lower.Rare.Reinsert
import Paper.Lower.Pattern.Enumeration

/-!
# Coherent reinsertion within each fixed flag pattern

The openings are taken on the pattern with the two clean flags changed
to replacements. Reinstating the Kraus labels restores the original
pattern. Every other flag is held fixed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_last pair_eq reinsert tracks tracks_sum)
open QuantumSwitch.Paper.Lower.Coherent (PairFamily)

variable {k n r m : ℕ} (C : Protocol k n) (ω : Pattern n)

theorem portion_overlap {Y : Type} [Fintype Y] (v w : Log C × Y → ℂ) :
    ∑ ω, overlap (portion C ω v) (portion C ω w) = overlap v w := by
  unfold overlap
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by simp [portion]

theorem portion_weight {Y : Type} [Fintype Y] (v : Log C × Y → ℂ) :
    ∑ ω, weight (portion C ω v) = weight v := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← overlap_self,portion_overlap]

theorem separated (D : Positions n) :
    Disjoint (positions D clean ω) (positions Dᶜ clean ω) := by
  apply Finset.disjoint_left.mpr
  exact fun _ h g => Finset.mem_compl.mp (Finset.mem_filter.mp g).1
    (Finset.mem_filter.mp h).1

variable [NeZero k]

theorem hole_portion (b : Bit) {s t : Fin n} (hst : s ≠ t)
    (hs : ω s = clean) (ht : ω t = clean) (v : Vector C) (z : Log C)
    (hp : (z.1 s).1 = clean) (hq : (z.1 t).1 = clean) :
    hole C b s t (portion C (switched ω s t) v) (pair s t z.1 (choices k) (choices k),z.2) =
      if pattern z.1 = ω then
        hole C b s t v (pair s t z.1 (choices k) (choices k),z.2)
      else 0 := by
  rw [hole_at C b hst,hole_at C b hst]
  by_cases h : pattern z.1 = ω <;> simp [portion,switched_eq hs ht hp hq,h]

namespace Experiment

variable (G : Experiment k r n) (b : Bit)

def gaps : PairFamily n (Emission k) C.env :=
  fun s t => (rate G.N.η : ℂ) • hole C b s t
    (portion C (switched ω s t) (G.output C b))

theorem reinsert_gaps {s t : Fin n} (hst : s ≠ t) (hs : ω s = clean) (ht : ω t = clean)
    (z : Log C) (i j : Fin r) :
    reinsert G.N.embedding (choices k) s t (G.gaps C ω b s t) z i j =
      if pattern z.1 = ω then
        reinsert G.N.embedding (choices k) s t
          ((rate G.N.η:ℂ) • hole C b s t (G.output C b)) z i j
      else 0 := by
  by_cases h : z.1 s = G.N.embedding i ∧ z.1 t = G.N.embedding j
  · have hp : (z.1 s).1 = clean := by rw [h.1]; rfl
    have hq : (z.1 t).1 = clean := by rw [h.2]; rfl
    simp only [reinsert,h,gaps,Pi.smul_apply,hole_portion C ω b hst hs ht _ z hp hq]
    split <;> simp
  simp [reinsert,h]

variable [NeZero r]

theorem per_pattern (hη : 0 < G.N.η.p) (hm : count ω ≤ m) (z : Log C) (i j : Fin r) :
    portion C ω (G.extracted C m b) (z,i,j) =
      ∑ s ∈ positions G.D clean ω, ∑ t ∈ positions G.Dᶜ clean ω,
        reinsert G.N.embedding (choices k) s t (G.gaps C ω b s t) z i j := by
  by_cases h : pattern z.1 = ω
  · subst ω
    rw [portion,ite_eq_left rfl,G.reinserted C b z i j hη hm]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    rw [G.reinsert_gaps C _ b (different G.D z.1 hs ht)
      (mem_clean _ _ |>.mp hs).2 (mem_clean _ _ |>.mp ht).2,ite_eq_left rfl]
  rw [portion,ite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
  have hst := fun he : s = t => Finset.disjoint_left.mp (separated ω G.D) hs (he.symm ▸ ht)
  rw [G.reinsert_gaps C ω b hst (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2,
    ite_eq_right h]

theorem assembled (hη : 0 < G.N.η.p) (hm : count ω ≤ m) {a d : ℕ}
    (ha : (positions G.D clean ω).card = a+1) (hd : (positions G.Dᶜ clean ω).card = d+1) :
    (tracks _ _ (separated ω G.D) ha hd).collect G.N.embedding (choices k) (G.gaps C ω b) =
      portion C ω (G.extracted C m b) := by
  funext ⟨z,i,j⟩
  rw [G.per_pattern C ω b hη hm]
  exact tracks_sum _ _ (separated ω G.D) ha hd (fun s t =>
    reinsert G.N.embedding (choices k) s t (G.gaps C ω b s t) z i j)

omit [NeZero r] in
theorem discarded (hm : ¬ count ω ≤ m) :
    portion C ω (G.extracted C m b) = 0 := by
  funext ⟨z,i,j⟩
  rw [portion]
  split
  · rename_i h
    exact G.dropped C b z i j (by rwa [h])
  · rfl

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
