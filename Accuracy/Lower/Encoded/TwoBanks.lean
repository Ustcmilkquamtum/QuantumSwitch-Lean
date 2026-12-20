import Accuracy.Lower.Encoded.Collection
import QuantumSwitch.Channels.Mixture

/-! # Independent supplies for the two active channels -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {S : Type} [DecidableEq S] {k : ℕ} [NeZero k] {m : ℕ}
    {P : Probability} {X Y : Register} {Ω Δ : Finset S}

theorem Supplies.bound {l : Bit} {σ : State Y} {d : Driver k (withBank k m X) Y Δ}
    (h : Supplies P l Ω σ d) :
    ∃ c : Driver k X Y (Ω ∪ Δ), ∀ (F : S → Box k) (A : Active k),
      (∀ s ∈ Ω, F s = oracle P l A) →
      CompleteBound (c.channel F)
        (Program.decode (d.channel F) (Words.productState (Port.choiState A) m)) (miss P Ω.card m) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro F A hF
  have hmix : Mixture (1-miss P Ω.card m) (c.channel F)
      (Program.decode (d.channel F) (Words.productState (Port.choiState A) m))
      (Channel.replacer σ) := by
    intro ρ
    rw [Program.decode_map,Channel.replacer_map,sub_sub_cancel]
    exact hc F A hF ρ
  simpa only [sub_sub_cancel] using hmix.complete
    (sub_le_self _ (miss_range P Ω.card m).1)

abbrev Bank (k m : ℕ) := Words m (Index k)

omit [NeZero k] in
theorem two_append (read : Channel (X × Programs k m) Y) (σ τ : State (Bank k m)) :
    Program.decode (Program.decode
      (read.comp (Channel.reindex (Equiv.prodAssoc X (Bank k m) (Bank k m)))) τ) σ =
      Program.decode read (σ.prod τ) := by
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro ρ
  rw [Program.decode_map,Program.decode_map,Program.decode_map,Wires.comp_map,
    Wires.reindex_map]
  congr 1
  ext ⟨x,u,v⟩ ⟨y,i,j⟩
  exact mul_assoc _ _ _

theorem two_banks {Θ : Finset S} (h₀ : 0 < P.p) (h : P.p ≤ 1/4) (x : X) (σ : State Y)
    (hd : Disjoint Ω (Δ ∪ Θ)) (hd' : Disjoint Δ Θ)
    (read : Driver k (.of (X × Programs k m)) Y Θ) :
    ∃ c : Driver k X Y (Ω ∪ (Δ ∪ Θ)), ∀ (F : S → Box k) (A B : Active k),
      (∀ s ∈ Ω, F s = oracle P 0 A) → (∀ s ∈ Δ, F s = oracle P 1 B) →
      CompleteBound (c.channel F) (Program.decode (read.channel F) (pairChoi m A B))
        (miss P Ω.card m + miss P Δ.card m) := by
  let i : Index k := (0,0)
  let z : withBank k m X := (x,fun _ => i)
  let e := Equiv.prodAssoc X (Bank k m) (Bank k m)
  let d := read.pre (X := withBank k m (withBank k m X)) (Channel.reindex e)
  obtain ⟨b,hb⟩ := (collect h₀ h 1 z σ d hd').bound
  obtain ⟨a,ha⟩ := (collect h₀ h 0 x σ b hd).bound
  refine ⟨a,?_⟩
  intro F A B hf hg
  have h₁ := ha F A hf
  have h₂ := (hb F B hg).pre (Program.append X (Words.productState (Port.choiState A) m))
  have he : d.channel F = (read.channel F).comp (Channel.reindex e) := by
    apply Wires.channel_eq_of_map_eq
    exact Circuit.run_pre _ _ _
  rw [he] at h₂
  have ht := h₁.trans h₂
  rw [pairChoi,← two_append (X := X) (Y := Y)]
  exact ht

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
