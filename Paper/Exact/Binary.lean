import Paper.Exact.Average
import Paper.Exact.Dimension
import Paper.Exact.Omitted
import Paper.Exact.OpenTensor
import Paper.Exact.QubitExact

/-!
# Letter Theorem 1 and Supplemental Theorem S2.7

The proof below takes the route through the *physical normalized* mixture.
The separate, unnormalized proof in QubitExact gives a second way to
handle the qubit step, including zero counts.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Exact

variable {M N d : ℕ}

theorem qubit_via_average (hm : 0 < M) (hn : 0 < N)
    (c : SwitchCircuit (.dim 2) M N) : ¬ c.Exact := by
  let A := Finset.univ.filter (fun s : Slots M N => s.isLeft)
  let B := Finset.univ.filter (fun s : Slots M N => ¬s.isLeft)
  have ha : A.Nonempty := ⟨Sum.inl ⟨0,hm⟩, by simp [A]⟩
  have hb : B.Nonempty := ⟨Sum.inr ⟨0,hn⟩, by simp [B]⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    exact (Finset.mem_filter.mp ht).2 ((Finset.mem_filter.mp hs).2)
  intro he
  have hs : Simulates c A B := by
    intro X Y
    refine Eq.trans ?_ (he X Y)
    change c.run _ = c.run (fun s => (Sum.elim (fun _ => X) (fun _ => Y) s).map)
    apply Circuit.run_congr
    intro s _
    cases s <;> simp [A, B, filled]
  obtain ⟨u,hu⟩ := selected_pair_average (Finset.subset_univ A) (Finset.subset_univ B)
    ha hb hd hs
  exact no_one_each u (inv_card_rate ha) (inv_card_rate hb) fun X Y => (hu X Y).2

/-- The complete switch cannot be realized exactly by a deterministic
QC–CC circuit of any fixed finite allocation, in any dimension at least 2. -/
theorem no_exact_switch (hd : 2 ≤ d) (c : SwitchCircuit (.dim d) M N) :
    ¬ c.Exact := by
  intro he
  obtain ⟨hm,hn⟩ := exact_both_queries hd he
  obtain ⟨q,hq⟩ := dimension_transfer hd he
  exact qubit_via_average hm hn q hq

end QuantumSwitch.Paper.Exact
