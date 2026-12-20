import Paper.Exact.Mixture
import QuantumSwitch.Circuits.Relabel
import QuantumSwitch.Circuits.Randomize
import QuantumSwitch.QueryComplexity.Switch

/-!
# S2.2. Physical implementation of the uniform selected-pair average

Each individual circuit is obtained by retaining two specified occurrences.
Relabelling them gives a common pair of input ports. A private uniform
instrument then samples the pair before any call. The simulator promise
is used only on homogeneous fillings, in `selected_sum`.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Exact

variable {S : Type} [DecidableEq S] {T : Register} {Ω A B : Finset S}
variable {i j : S}

private def twoNames (h : i ≠ j) : Slots 1 1 ↪ S where
  toFun := Sum.elim (fun _ => i) (fun _ => j)
  inj' := by
    rintro (a|a) (b|b) h'
    · rw [Subsingleton.elim a b]
    · exact (h h').elim
    · exact (h (Eq.symm h')).elim
    · rw [Subsingleton.elim a b]

private theorem twoNames_image (h : i ≠ j) :
    Finset.univ.map (twoNames h) = {i,j} := by
  ext k
  rw [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, _, rfl⟩
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Sum.inl 0, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr 0, Finset.mem_univ _, rfl⟩

theorem realized_pair (c : Simulator T Ω) (hi : i ∈ Ω) (hj : j ∈ Ω) (h : i ≠ j) :
    ∃ d : SwitchCircuit T 1 1, ∀ X Y : Channel T T, (d.output X Y).map =
      c.run (filled {i} {j} (Channel.idChannel T).map X.map Y.map) := by
  have sub : Finset.univ.map (twoNames h) ⊆ Ω := by
    rw [twoNames_image]
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  obtain ⟨d,hd⟩ := c.extract_named _ sub (fun _ => Channel.idChannel T)
  refine ⟨d, fun X Y => ?_⟩
  let U := filled {i} {j} (Channel.idChannel T).map X.map Y.map
  refine Eq.trans ?_ ((hd U).trans ?_)
  · apply Circuit.run_congr
    intro s _
    cases s
    · change X.map = U i
      simp [U, filled]
    · change Y.map = U j
      simp [U, filled, h.symm]
  · rw [twoNames_image]
    apply Circuit.run_congr
    intro s _
    by_cases hs : s = i
    · simp [hs,U]
    · by_cases ht : s = j <;> simp [U,filled,hs,ht]

omit [DecidableEq S] in
theorem inv_card_rate (h : A.Nonempty) : (A.card : ℝ)⁻¹ ∈ Set.Ioc 0 1 := by
  have hc : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr h
  exact ⟨inv_pos_of_pos (by linarith), inv_le_one_of_one_le₀ hc⟩

/-- Corollary S2.2, with an arbitrary finite target and named inventory.
The result states both the physical sampling identity and its value. -/
theorem selected_pair_average {c : Simulator T Ω} (hA : A ⊆ Ω) (hB : B ⊆ Ω)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hs : Simulates c A B) :
    ∃ d : SwitchCircuit T 1 1, ∀ X Y : Channel T T,
      (d.output X Y).map =
        ((A.card : ℂ) * B.card)⁻¹ • ∑ i ∈ A, ∑ j ∈ B,
          c.run (filled {i} {j} (Channel.idChannel T).map X.map Y.map) ∧
      (d.output X Y).map = (diluted (inv_card_rate ha) (inv_card_rate hb) X Y).map := by
  have : Nonempty (↥A) := ha.to_subtype
  have : Nonempty (↥B) := hb.to_subtype
  choose D hD using fun k : ↥A × ↥B => realized_pair c (hA k.1.2) (hB k.2.2)
    (fun e => Finset.disjoint_left.mp hd k.1.2 (e.symm ▸ k.2.2))
  refine ⟨Circuit.average D, fun X Y => ?_⟩
  have he : (SwitchCircuit.output (Circuit.average D) X Y).map =
      ((A.card : ℂ) * B.card)⁻¹ • ∑ i ∈ A, ∑ j ∈ B,
        c.run (filled {i} {j} (Channel.idChannel T).map X.map Y.map) := by
    unfold SwitchCircuit.output Circuit.channel
    dsimp only
    rw [Circuit.run_average]
    change _ • ∑ k, (SwitchCircuit.output (D k) X Y).map = _
    simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, Fintype.sum_prod_type,
      hD]
    rw [← Finset.sum_coe_sort A]
    simp only [← Finset.sum_coe_sort B]
  refine ⟨he, ?_⟩
  rw [he, selected_sum hA hB hd hs, diluted_map]
  have h1 : (A.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  have h2 : (B.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hb).ne'
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, smul_add, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    apply congrArg (fun z : ℂ => z • _) <;> field_simp

end QuantumSwitch.Paper.Exact
