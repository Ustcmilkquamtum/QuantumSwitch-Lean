import QuantumSwitch.Young.Tensor
import Mathlib.Data.Sym.Card

/-!
# Counting symmetric coordinates

A permutation of selected positions preserves their multiset of letters
and the ordered tuple on the remaining positions. Conversely any two
words with the same data are related by swaps within the selected set.
-/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young.Orbit

variable {T : Type} {n k : ℕ} {s : Finset (Fin n)}

theorem multiset_swap {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) (x : Words n T) :
    s.val.map (x ∘ swap i j) = s.val.map x := by
  have he : s.map (swap i j).toEmbedding = s := by
    ext a
    rw [Finset.mem_map_equiv]
    change swap i j a ∈ s ↔ a ∈ s
    by_cases h : a = i
    · simp [h,hi,hj]
    by_cases h' : a = j
    · simp [h',hi,hj]
    rw [swap_apply_of_ne_of_ne h h']
  have hm : s.val.map (swap i j) = s.val :=
    (Finset.map_val (swap i j).toEmbedding s).symm.trans (congrArg Finset.val he)
  rw [← Multiset.map_map, hm]

theorem orbit {v : Words n T → ℂ}
    (hv : ∀ i ∈ s, ∀ j ∈ s, ∀ x : Words n T, v (x ∘ swap i j) = v x)
    {x y : Words n T} (he : s.val.map x = s.val.map y)
    (hc : ∀ i ∉ s, x i = y i) : v x = v y := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have hxy : x = y := funext fun i => hc i (by simp)
    rw [hxy]
  | @insert i s hi ih =>
    have hi' := Finset.mem_insert_self i s
    have hx : x i ∈ (insert i s).val.map y := he ▸ Multiset.mem_map.mpr ⟨i,hi',rfl⟩
    obtain ⟨j,hj,hj'⟩ := Multiset.mem_map.mp hx
    let w := y ∘ swap i j
    have hw : w i = x i := by simp [w, hj']
    have hm : (insert i s).val.map x = (insert i s).val.map w :=
      he.trans (multiset_swap hi' hj y).symm
    rw [Finset.insert_val_of_notMem hi, Multiset.map_cons, Multiset.map_cons, hw] at hm
    have hc' : ∀ l ∉ s, x l = w l := by
      intro l hl
      by_cases he' : l = i
      · rw [he', hw]
      have hn : l ∉ insert i s := by simp [he',hl]
      have hlj : l ≠ j := fun e => hn (e.symm ▸ hj)
      exact (hc l hn).trans (congrArg y (swap_apply_of_ne_of_ne he' hlj)).symm
    exact (ih (fun a ha b hb => hv a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)) ((Multiset.cons_inj_right _).mp hm) hc').trans
      (hv i hi' j hj y)

abbrev Subsets (n k : ℕ) := ↥(Finset.univ.powersetCard k : Finset (Finset (Fin n)))

theorem subset_card (s : Subsets n k) : s.val.card = k :=
  (Finset.mem_powersetCard.mp s.property).2

abbrev Code (T : Type) (s : Subsets n k) := Sym T k × (↥(s.valᶜ) → T)

def code (s : Subsets n k) (x : Words n T) : Code T s :=
  (⟨s.val.val.map x, by rw [Multiset.card_map]; exact subset_card s⟩,fun j => x j)

theorem same_code (s : Subsets n k) (v : Words n T → ℂ)
    (hv : ∀ i ∈ s.val, ∀ j ∈ s.val, ∀ x : Words n T, v (x ∘ swap i j) = v x)
    {x y : Words n T} (he : code s x = code s y) : v x = v y :=
  orbit hv (congrArg (fun z => z.1.val) he)
    (fun i hi => congrFun (congrArg Prod.snd he) ⟨i,Finset.mem_compl.mpr hi⟩)

variable (T) [Fintype T] [DecidableEq T]

theorem code_size (s : Subsets n k) :
    Fintype.card (Code T s) =
      (Fintype.card T + k - 1).choose k * (Fintype.card T) ^ (n-k) := by
  rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, subset_card, Fintype.card_fin]

theorem count_codes (n k : ℕ) :
    Fintype.card (Σ s : Subsets n k, Code T s) =
      n.choose k * (Fintype.card T + k - 1).choose k * (Fintype.card T) ^ (n-k) := by
  rw [Fintype.card_sigma]
  simp only [code_size, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]

end QuantumSwitch.Young.Orbit
