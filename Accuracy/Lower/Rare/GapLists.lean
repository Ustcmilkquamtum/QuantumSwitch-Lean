import Accuracy.Lower.Rare.GapFilter

/-!
# Chronological lists after changing the two flags

The list of clean records in the new pattern is precisely the original
list with the vacancy omitted, in the same order.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask positions)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other pair_swap tracks)
open QuantumSwitch.Paper.Lower.Environment (lift window)
open QuantumSwitch.Paper.Lower.Coherent (kept kept_ne)

variable {k n r a d : ℕ} (D : Positions n) (ω : Pattern n)

theorem switched_comm (s t : Fin n) : switched ω s t = switched ω t s := by
  by_cases h : s = t
  · rw [h]
  exact pair_swap h _ _ _

theorem clean_switched {s t : Fin n} (ht : t ∉ D) :
    positions D clean (switched ω s t) = (positions D clean ω).erase s := by
  ext i
  unfold positions
  rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_filter]
  by_cases hi : i = s
  · subst i
    simp [switched,replace,clean]
  by_cases hj : i = t
  · subst i
    simp [ht]
  simp [switched,hi,pair_other hi hj]

variable [NeZero k] (C : Protocol k n) (N : Noise k r) (v : State C) (j : ℕ)

def onList (e : Fin a ↪o Fin n) : ℝ :=
  let u := mask C Prod.fst ω v
  weight (u - lift C N.embedding e (window (Fin r) a j) u)

theorem list_value (e : Fin a ↪o Fin n) (ha : (positions D clean ω).card = a)
    (he : ∀ i, e i ∈ positions D clean ω) :
    onList ω C N v j e = cleanLoss C N D v j ω := by
  subst a
  rw [Finset.orderEmbOfFin_unique' rfl he]
  rfl

theorem shortened (e : Fin (a+1) ↪o Fin n) (ha : (positions D clean ω).card = a+1)
    (he : ∀ i, e i ∈ positions D clean ω)
    (p : Fin (a+1)) {t : Fin n} (ht : t ∉ D) :
    onList (switched ω (e p) t) C N v j (kept e p) =
      cleanLoss C N D v j (switched ω (e p) t) := by
  apply list_value
  · rw [clean_switched D ω ht,Finset.card_erase_of_mem (he p),ha]
    simp
  · intro i
    rw [clean_switched D ω ht,Finset.mem_erase]
    exact ⟨kept_ne p e i,he (p.succAbove i)⟩

namespace Experiment

variable (G : Experiment k r n) (b : Bit)

def loss (ω : Pattern n) : ℝ :=
  cleanLoss C G.N G.D (G.state C b) j ω + cleanLoss C G.N G.Dᶜ (G.state C b) j ω

theorem loss_nonneg : 0 ≤ G.loss C j b ω :=
  add_nonneg (weight_nonneg _) (weight_nonneg _)

set_option maxHeartbeats 600000 in
theorem gap_loss (ha : (positions G.D clean ω).card = a+1)
    (hd : (positions G.Dᶜ clean ω).card = d+1)
    (p : Fin (a+1)) (q : Fin (d+1)) :
    let L := tracks _ _ (separated ω G.D) ha hd
    let h := G.gaps C ω b
    weight (h (L.left p) (L.right q) - L.trim G.N.embedding h p q j) ≤
      rate G.N.η ^ 2 * G.loss C j b (switched ω (L.left p) (L.right q)) := by
  intro L h
  have hl (i : Fin (a+1)) : L.left i ∈ positions G.D clean ω :=
    (positions G.D clean ω).orderEmbOfFin_mem ha i
  have hr (i : Fin (d+1)) : L.right i ∈ positions G.Dᶜ clean ω :=
    (positions G.Dᶜ clean ω).orderEmbOfFin_mem hd i
  let τ := switched ω (L.left p) (L.right q)
  have h1 : onList τ C G.N (G.state C b) j (Paper.Lower.Coherent.kept L.left p) =
      cleanLoss C G.N G.D (G.state C b) j τ :=
    shortened G.D ω C G.N (G.state C b) j L.left ha hl p
      (Finset.mem_compl.mp (Finset.mem_filter.mp (hr q)).1)
  have h2 : onList τ C G.N (G.state C b) j (Paper.Lower.Coherent.kept L.right q) =
      cleanLoss C G.N G.Dᶜ (G.state C b) j τ := by
    unfold τ
    rw [switched_comm]
    exact shortened G.Dᶜ ω C G.N (G.state C b) j L.right hd hr q
      (Finset.notMem_compl.mpr (Finset.mem_filter.mp (hl p)).1)
  unfold h
  rw [Paper.Lower.Coherent.Lists.trim,G.gaps_state,map_smul,map_smul,
    ← smul_sub,Frame.weight_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,loss,
    ← h1,← h2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact read_discard C b (Paper.Lower.Coherent.kept L.left p) (kept_ne p L.left)
    (fun i => L.sep (p.succAbove i) q) (Paper.Lower.Coherent.kept L.right q)
    (fun i => (L.sep p (q.succAbove i)).symm) (kept_ne q L.right)
    (L.sep p q) G.N.embedding j (mask C Prod.fst τ (G.state C b))

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
