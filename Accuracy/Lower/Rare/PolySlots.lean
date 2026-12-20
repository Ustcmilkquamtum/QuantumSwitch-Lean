import Accuracy.Lower.Rare.PolyGate

/-!
# Per-pattern bidegrees and derivatives

Only actual clean positions contribute to the degree. An out-of-range
clean record has zero amplitude and its unit replacement vanishes too.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT MvPolynomial Function
open QuantumSwitch.Haar (BiHom bvalue)
open QuantumSwitch.Paper.Lower.Pattern (degree tagged_hom tagged_diff)

variable {k n r : ℕ} [NeZero k] (D : Positions n) (P : Probability) (N : Noise k r)
    (h : Fin n → Emission k)

def cleanAt (D : Positions n) (h : Fin n → Emission k) :=
  FlagWindow.positions D clean (pattern h)

omit [NeZero k] in
theorem mem_clean {s : Fin n} :
    s ∈ cleanAt D h ↔ s ∈ D ∧ (h s).1 = clean := Finset.mem_filter

omit [NeZero k] in
theorem different {s t : Fin n} (hs : s ∈ cleanAt D h) (ht : t ∈ cleanAt Dᶜ h) : s ≠ t := by
  rintro rfl
  exact (Finset.mem_compl.mp (mem_clean _ _ |>.mp ht).1) (mem_clean _ _ |>.mp hs).1

omit [NeZero k] in
theorem clean_count : (cleanAt D h).card ≤ count (pattern h) := by
  apply Finset.card_le_card
  intro s hs
  have he := (mem_clean D h |>.mp hs).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,show (h s).1.isSome = true by rw [he]; rfl⟩

def freeSlots (s : Fin n) : PolySlot k r := freeGate P N (side D s) (h s)

theorem free_hom (s : Fin n) (y x : Code k) :
    BiHom (degree (cleanAt D h) s) (degree (cleanAt Dᶜ h) s) (freeSlots D P N h s y x) := by
  by_cases he : (h s).1 = clean
  · by_cases hs : s ∈ D
    · simp only [degree,mem_clean,Finset.mem_compl,he,hs,not_true_eq_false,
        true_and,false_and,ite_true,ite_false,freeSlots,freeGate,side]
      exact lift_hom P N 0 (fun v u => (tagged_hom N.embedding (h s) v u).1) y x
    · simp only [degree,mem_clean,Finset.mem_compl,he,hs,not_false_eq_true,
        true_and,false_and,ite_true,ite_false,freeSlots,freeGate,side,one_ne_zero]
      exact lift_hom P N 1 (fun v u => (tagged_hom N.embedding (h s) v u).2) y x
  · simp only [degree,mem_clean,he,and_false,ite_false,freeSlots,freeGate,Matrix.map_apply]
    exact BiHom.const _

theorem free_diff (s : Fin n) (a : Variable k r) :
    (freeSlots D P N h s).map (pderiv (.inl a)) =
      (if s ∈ cleanAt D h then (entryGate P N 0 a (h s)).map C else 0) ∧
    (freeSlots D P N h s).map (pderiv (.inr a)) =
      (if s ∈ cleanAt Dᶜ h then (entryGate P N 1 a (h s)).map C else 0) := by
  by_cases he : (h s).1 = clean
  · obtain ⟨ha,hb,hc,hd⟩ := tagged_diff N.embedding a (h s)
    by_cases hs : s ∈ D
    · simp only [freeSlots,freeGate,side,he,hs,mem_clean,Finset.mem_compl,
        not_true_eq_false,false_and,ite_true,ite_false,lift_deriv,ha,hc,
        lift_constant,lift_zero,entryGate,and_self]
    · simp only [freeSlots,freeGate,side,he,hs,mem_clean,Finset.mem_compl,
        not_false_eq_true,false_and,ite_true,ite_false,one_ne_zero,lift_deriv,hb,hd,
        lift_constant,lift_zero,entryGate,and_self]
  · simp only [freeSlots,freeGate,he,mem_clean,and_false,ite_false]
    constructor <;> ext y x : 2 <;> simp

theorem free_left {t : Fin n} (ht : t ∈ cleanAt Dᶜ h)
    (b a : Variable k r) (s : Fin n) :
    (update (freeSlots D P N h) t ((entryGate P N 1 b (h t)).map C) s).map
        (pderiv (.inl a)) =
      if s ∈ cleanAt D h then (entryGate P N 0 a (h s)).map C else 0 := by
  by_cases he : s = t
  · subst s
    rw [update_self,ite_eq_right (fun hs => different D h hs ht rfl)]
    ext y x : 2
    simp
  rw [update_of_ne he]
  exact (free_diff D P N h s a).1

theorem Experiment.free_eval (G : Experiment k r n) (s : Fin n) :
    (freeSlots G.D G.P G.N h s).map (bvalue G.W G.V) = G.run.family s (h s) := by
  rw [freeSlots,free_value,G.family (l := side G.D s) (mem_sites.mpr rfl)]
  rfl

end QuantumSwitch.Accuracy.Lower.Rare
