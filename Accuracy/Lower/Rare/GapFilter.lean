import Accuracy.Lower.Rare.GapSupport

/-!
# A Bell opening commutes with projections on the remaining records
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Function Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_scale bell)
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other sum_three)
open QuantumSwitch.Paper.Lower.Reverse (Block ports overwrite overwrite_update overwrite_out)
open QuantumSwitch.Paper.Lower.Environment (records lift window window_lift discard_two)
open QuantumSwitch.Paper.Lower.Coherent (filterLog)

variable {k n r a d : ℕ} [NeZero k] (C : Protocol k n) (b : Bit) {s t : Fin n}

def readHole (s t : Fin n) (v : State C) : Log C → ℂ :=
  hole C b s t (read C (b,both,both) v)

theorem readHole_bound (hst : s ≠ t) (v : State C) :
    weight (readHole C b s t v) ≤ weight v :=
  (hole_bound C b hst _).trans (read_bound C _ _)

theorem readHole_sub (s t : Fin n) (v w : State C) :
    readHole C b s t (v-w) = readHole C b s t v - readHole C b s t w := by
  funext z
  simp only [readHole,map_sub,hole,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  split <;> simp

theorem Experiment.gaps_state (G : Experiment k r n) (ω : Pattern n) (s t : Fin n) :
    G.gaps C ω b s t =
      (rate G.N.η:ℂ) • readHole C b s t (mask C Prod.fst (switched ω s t) (G.state C b)) := by
  rw [gaps,← G.read_state,readHole]
  rfl

variable (e : Fin a ↪o Fin n) (hs : ∀ i, e i ≠ s) (ht : ∀ i, e i ≠ t)

omit [NeZero k] in
include hs ht in
theorem read_entry (M : CMatrix (Words a (Emission k))) (v : State C)
    (h : Fin n → Emission k) (l : C.env) (u w x : Fin k) :
    read C (b,both,both) ((records C e).act M v)
      ((pair s t h (inputPair b u w x) (outputPair b u w x),l),u,w) =
      ∑ y, M (h ∘ e) y * read C (b,both,both) v
        ((pair s t (overwrite e.toEmbedding h y) (inputPair b u w x) (outputPair b u w x),l),
          u,w) := by
  have hp : pair s t h (inputPair b u w x) (outputPair b u w x) ∘ e = h ∘ e :=
    funext fun i => pair_other (hs i) (ht i) _ _ _
  have hh (w' : State C) (h' : Fin n → Emission k) :
      read C (b,both,both) w' ((h',l),u,w) = w' (u,h',l,display (b,both,both) w) := rfl
  simp only [hh,Block.act_apply,records,hp]
  simp only [pair,overwrite_update _ hs,overwrite_update _ ht]

include hs ht in
theorem read_filter (ι : Fin r ↪ Emission k) (j : ℕ) (v : State C) :
    filterLog ι e j (readHole C b s t v) =
      readHole C b s t (lift C ι e (window (Fin r) a j) v) := by
  symm
  funext ⟨h,l⟩
  have he (x : Words a (Emission k)) : overwrite e.toEmbedding h x s = h s :=
    overwrite_out _ hs _ _
  have hf (x : Words a (Emission k)) : overwrite e.toEmbedding h x t = h t :=
    overwrite_out _ ht _ _
  simp only [readHole,hole,filterLog,lift,Block.act_apply,ports,he,hf,
    read_entry C b e hs ht]
  split
  · simp only [sum_three,← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp

include hs ht in
theorem read_discard (f : Fin d ↪o Fin n) (h1 : ∀ i, f i ≠ s) (h2 : ∀ i, f i ≠ t)
    (hst : s ≠ t) (ι : Fin r ↪ Emission k) (j : ℕ) (v : State C) :
    weight (readHole C b s t v - filterLog ι e j (filterLog ι f j (readHole C b s t v))) ≤
      weight (v - lift C ι e (window (Fin r) a j) v) +
      weight (v - lift C ι f (window (Fin r) d j) v) := by
  rw [read_filter C b f h1 h2,read_filter C b e hs ht,← readHole_sub]
  exact (readHole_bound C b hst _).trans (discard_two window_lift _)

end QuantumSwitch.Accuracy.Lower.Rare
