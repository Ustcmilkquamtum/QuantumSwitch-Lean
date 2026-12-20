import Accuracy.Lower.Rare.Openings
import Paper.Lower.Pattern.Insert

/-!
# Recovering the extracted vector by coherent reinsertion
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.Frame (Pair)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_last pair_eq reinsert sum_move)
open QuantumSwitch.Haar (bvalue mixed factor invSquare)

variable {k n r m : ℕ} [NeZero k] [NeZero r] (C : Protocol k n)

omit [NeZero k] [NeZero r] in
theorem opening_eq (b : Bit) (F : Haar.Coeffs (Fin k) (Fin r)) (i j : Fin r) :
    opening b F i j = ∑ u, ∑ v, ∑ x : Fin k,
      mixed (abEntry b i u v x) (baEntry b j u v x) (F u v) := by
  unfold opening abEntry baEntry
  split <;> rfl

namespace Experiment

variable (G : Experiment k r n) (b : Bit) (z : Log C) (i j : Fin r)

omit [NeZero r] in
theorem dropped (hm : ¬ count (pattern z.1) ≤ m) :
    G.extracted C m b (z,i,j) = 0 := by
  simp [extracted,opening_eq,coefficients,hm,mixed]

omit [NeZero r] in
theorem retained (hm : count (pattern z.1) ≤ m) :
    G.extracted C m b (z,i,j) = factor (Fin k) (Fin r) * invSquare (dims k r) *
      ∑ s ∈ cleanAt G.D z.1, ∑ t ∈ cleanAt G.Dᶜ z.1, ∑ u, ∑ v, ∑ x, G.term C b z i j s t u v x := by
  rw [extracted,← mul_assoc]
  simp only [opening_eq,map_sum,G.mixed_coeff C z _ _ b _ _ hm,
    sum_move (cleanAt G.D z.1) (cleanAt G.Dᶜ z.1),term]

theorem reinserted (hη : 0 < G.N.η.p) (hm : count (pattern z.1) ≤ m) :
    G.extracted C m b (z,i,j) =
      ∑ s ∈ cleanAt G.D z.1, ∑ t ∈ cleanAt G.Dᶜ z.1,
        reinsert G.N.embedding (choices k) s t
          ((rate G.N.η:ℂ) • hole C b s t (G.output C b)) z i j := by
  rw [G.retained C b z i j hm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht =>
    G.opening_term C b z i j hη (mem_clean _ _ |>.mp hs).1 (mem_clean _ _ |>.mp ht).1

end Experiment

def portion {Y : Type} (ω : Pattern n) (w : Log C × Y → ℂ) (z : Log C × Y) : ℂ :=
  if pattern z.1.1 = ω then w z else 0

def switched (ω : Pattern n) (s t : Fin n) := pair s t ω replace replace

omit [NeZero k] in
theorem pattern_pair (s t : Fin n) (h : Fin n → Emission k) (e f : Emission k) :
    pattern (pair s t h e f) = pair s t (pattern h) e.1 f.1 := by
  funext u
  by_cases hu : u = s
  · subst u; simp [pattern]
  by_cases hv : u = t
  · subst u; simp [pair,pattern,hu]
  simp [pair,pattern,hu,hv]

omit [NeZero k] in
theorem switched_eq {h : Fin n → Emission k} {ω : Pattern n} {s t : Fin n}
    (hs : ω s = clean) (ht : ω t = clean) (hp : (h s).1 = clean) (hq : (h t).1 = clean)
    (b : Bit) (u v x : Fin k) :
    pattern (pair s t h (inputPair b u v x) (outputPair b u v x)) = switched ω s t ↔
      pattern h = ω := by
  have he : (inputPair b u v x).1 = replace := by unfold inputPair; split <;> rfl
  have hf : (outputPair b u v x).1 = replace := by unfold outputPair; split <;> rfl
  rw [pattern_pair,he,hf,switched]
  refine ⟨fun h' => ?_,fun h' => by rw [h']⟩
  have hh := congrArg (fun z => pair s t z clean clean) h'
  rwa [pair_last,pair_last,pair_eq (pattern h) hp hq,pair_eq ω hs ht] at hh

end QuantumSwitch.Accuracy.Lower.Rare
