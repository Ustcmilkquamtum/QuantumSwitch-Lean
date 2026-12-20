import Paper.Exact.Impossible
import QuantumSwitch.QueryComplexity.Switch

/-!
# Exact impossibility on qubit targets (Supplement S2)

A joint coefficient fixes the output of the sum of the retained-pair
circuits. Each summand obeys the causal tests in its own fixed Kraus
decomposition. The argument still applies if the index set is empty.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT QuantumSwitch.Circuit
open scoped Matrix

variable {S : Type} [DecidableEq S] {Ω A B : Finset S} {i j : S}

theorem ad_pair (i j : S) (U V : Q) :
    (fun s => ad (putPair i j U V s)) =
      filled {i} {j} (Channel.idChannel Bit).map (ad U) (ad V) := by
  funext s
  by_cases hi : s = i
  · subst s; simp [filled]
  · by_cases hj : s = j
    · subst s; simp [putPair, filled, hi]
    · simp [putPair, filled, hi, hj, ad_one_map]

/-- Theorem S2.4 on the entire domain of qubit channels. -/
theorem no_one_use {i j : S} (h : i ≠ j) (c : QubitCircuit {i,j})
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    ¬ ∀ X Y : Channel Bit Bit,
      c.run (filled {i} {j} (Channel.idChannel Bit).map X.map Y.map) =
        (diluted ha hb X Y).map := by
  intro he
  apply no_one_use_unitary h c ha hb
  intro U V hU hV
  rw [ad_pair]
  exact he (unitaryChannel U hU) (unitaryChannel V hV)

/-- The standard one-use inventory form of Theorem S2.4. -/
theorem no_one_each {a b : ℝ} (c : SwitchCircuit (Register.dim 2) 1 1)
    (ha : a ∈ Set.Ioc 0 1) (hb : b ∈ Set.Ioc 0 1) :
    ¬ ∀ X Y, (c.output X Y).map = (diluted ha hb X Y).map := by
  let i : Slots 1 1 := .inl 0
  let j : Slots 1 1 := .inr 0
  have hΩ : Finset.univ = ({i,j} : Finset (Slots 1 1)) := by
    ext s
    rcases s with u|v
    · rw [Subsingleton.elim u 0]; simp [i]
    · rw [Subsingleton.elim v 0]; simp [j]
  intro he
  apply no_one_use (by decide : i ≠ j) (c.castSlots hΩ) ha hb
  intro X Y
  rw [run_castSlots, ← he]
  change c.run _ = c.run (fun s => (Sum.elim (fun _ => X) (fun _ => Y) s).map)
  apply run_congr
  intro s _
  rcases s with u|v
  · rw [Subsingleton.elim u 0]; simp [i, filled]
  · rw [Subsingleton.elim v 0]; simp [i, j, filled]

def keepPair (c : QubitCircuit Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) : QubitCircuit {i,j} :=
  (c.retain {i,j} (fun _ => Channel.idChannel Bit)).castSlots
    (Finset.inter_eq_right.mpr (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)))

theorem run_keepPair (c : QubitCircuit Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) (U V : Q) :
    (keepPair c hi hj).run (fun s => ad (putPair i j U V s)) =
      c.run (filled {i} {j} (Channel.idChannel Bit).map (ad U) (ad V)) := by
  rw [ad_pair, keepPair, run_castSlots, run_retain]
  apply run_congr
  intro s hs
  by_cases h : s ∈ ({i,j} : Finset S)
  · simp only [h, ite_true]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [filled, h.1, h.2]

/-- The contradiction at the *unnormalized* coefficient of the mixture.
No positivity of the number of either type of slot is needed. -/
theorem no_exact_named (c : QubitCircuit Ω) (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (hd : Disjoint A B) : ¬ Simulates c A B := by
  intro hs
  let J := ↥A × ↥B
  let i : J → S := fun r => r.1
  let j : J → S := fun r => r.2
  have hij (r : J) : i r ≠ j r :=
    fun e => Finset.disjoint_left.mp hd r.1.property (by
      change r.1.val = r.2.val at e
      rw [e]; exact r.2.property)
  let q : ∀ r, QubitCircuit {i r, j r} :=
    fun r => keepPair c (hA r.1.property) (hB r.2.property)
  apply no_collection i j hij q (one_ne_zero : (1 : ℂ) ≠ 0)
  intro U V hU hV
  refine ⟨(B.card : ℂ) - 1, (A.card : ℂ) - 1,
    ((A.card : ℂ) - 1) * ((B.card : ℂ) - 1), ?_⟩
  let X := unitaryChannel U hU
  let Y := unitaryChannel V hV
  have hX : X.map = ad U := rfl
  have hY : Y.map = ad V := rfl
  have hI : (Channel.idChannel Bit).map = ad 1 := ad_one_map.symm
  have ht := selected_sum hA hB hd hs X Y
  rw [unitary_switch hX hY, unitary_switch hX hI, unitary_switch hI hY,
    unitary_switch hI hI, switched_id_left, switched_id_left, switched_id_right] at ht
  rw [one_smul, ← ht]
  change (∑ r : ↥A × ↥B,
    (keepPair c (hA r.1.property) (hB r.2.property)).run
      (fun s => ad (putPair r.1.val r.2.val U V s))) = _
  simp only [Fintype.sum_prod_type, run_keepPair, hX, hY]
  let f (i j : S) := c.run (filled {i} {j} (Channel.idChannel Bit).map (ad U) (ad V))
  refine Eq.trans ?_ (Finset.sum_coe_sort A (fun i => ∑ j ∈ B, f i j))
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_coe_sort B (f i))

/-- The complete two-label impossibility for every finite allocation. -/
theorem no_qubit_exact {M N : ℕ} (c : SwitchCircuit (Register.dim 2) M N) :
    ¬ SwitchCircuit.Exact c := by
  let A := Finset.univ.filter (fun s : Slots M N => s.isLeft)
  let B := Finset.univ.filter (fun s : Slots M N => ¬s.isLeft)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact (Finset.mem_filter.mp ht).2 ((Finset.mem_filter.mp hs).2)
  intro he
  apply no_exact_named c (Finset.subset_univ A) (Finset.subset_univ B) hd
  intro X Y
  refine Eq.trans ?_ (he X Y)
  change c.run _ = c.run (fun s => (Sum.elim (fun _ => X) (fun _ => Y) s).map)
  apply run_congr
  intro s _
  cases s <;> simp [A, B, filled]

end QuantumSwitch.Paper.Exact
