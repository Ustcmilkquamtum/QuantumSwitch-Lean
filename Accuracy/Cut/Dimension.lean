import Accuracy.Cut.OneCut

/-! # Named channel allocations and the embedded data register -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score Circuit

variable {T : Register} {M N : ℕ} {c : SwitchCircuit T M N} {ε : ℝ}

def label : Slots M N → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem num_label :
    num (label (M := M) (N := N)) Finset.univ = M := by
  have hs (s : Finset (Slots M N)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [num,hs,Finset.sum_filter]
  simp [Slots, Fintype.sum_sum_type,label]

theorem num_other :
    num (other (label (M := M) (N := N))) Finset.univ = N := by
  have hs (s : Finset (Slots M N)) : s.card = ∑ _ ∈ s, (1 : ℕ) := by simp
  rw [num,hs,Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp [label,other]

theorem left_simulation (h : c.Simulates ε) : Simulates label c 0 ε := by
  intro A B
  have he : process label c A B = c.output A B := by
    have hf : (fun s : Slots M N => if label s then A else B) =
        Sum.elim (fun _ => A) (fun _ => B) := by
      funext s
      cases s <;> rfl
    rw [process, hf]
    rfl
  rw [he]
  exact h A B

theorem right_simulation (h : c.Simulates ε) : Simulates (other label) c 1 ε := by
  intro A B
  have he : process (other label) c A B = c.output B A := by
    have hf : (fun s : Slots M N => if other label s then A else B) =
        Sum.elim (fun _ => B) (fun _ => A) := by
      funext s
      cases s <;> rfl
    rw [process,hf]
    rfl
  rw [he]
  exact h B A

theorem reserve (k r : ℕ) (h : k+r ≤ Fintype.card T) :
    ∃ V : ReferenceIsometry (Fin k) T, ∃ f : Fin r ↪ T, ∀ i, Outside V (f i) := by
  let g := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k ⊕ Fin r) ≤ Fintype.card T by simpa using h)
  obtain ⟨g⟩ := g
  let l : Fin k → T := fun i => g (Sum.inl i)
  have hl : Function.Injective l := fun i j hij => Sum.inl.inj (g.injective hij)
  refine ⟨ReferenceIsometry.ofInjective l hl, ⟨fun i => g (Sum.inr i), ?_⟩, ?_⟩
  · exact fun i j hij => Sum.inr.inj (g.injective hij)
  · intro i j
    change (if g (Sum.inr i) = g (Sum.inl j) then (1 : ℂ) else 0) = 0
    exact ite_eq_right fun hh => by cases g.injective hh

theorem one_large (hd : 5 ≤ Fintype.card T) {c : SwitchCircuit T M 1} (h : c.Simulates ε)
    (hε : 0 < ε) (h₁ : ε ≤ threshold 28) :
    rate 28 / 9 * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (M : ℝ) := by
  let k := Fintype.card T - 3
  have hk : 2 ≤ k := by unfold k; omega
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨V,f,hf⟩ := reserve (T := T) k 3 (by unfold k; omega)
  have hw := one_cut V num_other (left_simulation h) (by simpa using hk)
    (hf 0) (hf 1) (hf 2) (f.injective.ne (by decide)) hε h₁
  rw [num_label,Fintype.card_fin] at hw
  have hk' : (Fintype.card T : ℝ) ≤ 3 * k := by
    exact_mod_cast (show Fintype.card T ≤ 3*k by unfold k; omega)
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hw
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2
  have hr := mul_le_mul_of_nonneg_left hs (rate_pos 28).le
  linarith

end QuantumSwitch.Accuracy.Cut
