import Accuracy.Lower.Rare.IdealPieces

/-!
# Error estimates for events on the public labels

A single event may collect many public labels. In particular the
complement of the valid set incurs only one copy of the error.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair Bound weight_prod runVec)
open scoped ComplexConjugate

variable {k : ℕ} {E F H : Type} [Fintype E] [Fintype F] [Fintype H]

def event (D : Finset Address) : Matrix (Address × Pair k) (View k × Fin k) ℂ :=
  Matrix.of fun z x => if z.1 ∈ D then readout z.1 z.2 x else 0

theorem event_weight (D : Finset Address) (v : View k × Fin k → ℂ) :
    weight (event D *ᵥ v) = ∑ d ∈ D, weight (readout d *ᵥ v) := by
  rw [weight_prod,← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun d => d ∈ D)
    (f := fun d => weight (fun i => (event D *ᵥ v) (d,i))) (by
      intro d _ hd
      by_contra hn
      apply hd
      simp [event,Matrix.mulVec,dotProduct,hn,weight])]
  rw [show Finset.univ.filter (fun d => d ∈ D) = D by ext; simp]
  apply Finset.sum_congr rfl
  intro d hd
  simp [event,hd,Matrix.mulVec,dotProduct]
  rfl

theorem event_bound (D : Finset Address) : Bound 1 (event (k := k) D) := by
  intro v
  rw [event_weight,one_mul,← readout_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
    (fun _ _ _ => weight_nonneg _)

theorem event_test (K : E → CMatrix (View k)) (b : Bit) (S : Mask) (D : Finset Address) :
    (Frame.test K (probe b S) (probe b S) ((event D)ᴴ * event D)).re =
      ∑ d ∈ D, weight (piece K b S d) := by
  rw [Frame.test_weight,Complex.ofReal_re]
  simp_rw [event_weight,readout_piece,weight_prod (piece K b S _)]
  exact Finset.sum_comm

def Close (K : E → CMatrix (View k)) (L : F → CMatrix (View k)) (ε : ℝ) : Prop :=
  ∃ Φ Ψ : Channel (View k) (View k), Φ.map = MatrixMap.ofKraus K ∧
    Ψ.map = MatrixMap.ofKraus L ∧ CompleteBound Φ Ψ ε

namespace Close

variable [NeZero k] {K : H → CMatrix (View k)} {L : F → CMatrix (View k)}
  {A : Branches k E} {B : Branches k F} {P : Probability} {ε : ℝ}

omit [NeZero k] in
theorem symm (h : Close K L ε) : Close L K ε := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,he⟩ := h
  exact ⟨Ψ,Φ,hΨ,hΦ,he.symm⟩

theorem total (h : Close K L ε) (b : Bit) (S : Mask) :
    ∑ d, weight (piece K b S d) = 1 := by
  obtain ⟨Φ,_,hΦ,_⟩ := h
  exact piece_sum hΦ b S

theorem piece_bound (h : Close K L ε) (b : Bit) (S : Mask) (d : Address) :
    weight (piece K b S d) ≤ 1 := by
  conv => rhs; rw [← h.total b S]
  exact Finset.single_le_sum (f := fun d => weight (piece K b S d))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ d)

theorem piece_error (h : Close K L ε) (b : Bit) (S : Mask) (d : Address) :
    weight (piece K b S d) - weight (piece L b S d) ≤ ε := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,he⟩ := h
  simpa only [piece_test] using Frame.test_effect he hΦ hΨ (probe_weight b S)
    (readout_bound d)

theorem selected_error (h : Close K (ideal A B P) ε) (b : Bit) :
    |weight (selected K b) - P.p^2| ≤ ε := by
  rw [← selected_weight A B P b,abs_le]
  refine ⟨?_,h.piece_error b both (b,both,both)⟩
  rw [← neg_le_neg_iff,neg_neg,neg_sub]
  exact h.symm.piece_error b both (b,both,both)

theorem invalid_error (h : Close K (ideal A B P) ε) (b : Bit) (S : Mask) :
    ∑ d ∈ (valid b S)ᶜ, weight (piece K b S d) ≤ ε := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,he⟩ := h
  have ht := Frame.test_effect he hΦ hΨ (probe_weight b S) (event_bound (valid b S)ᶜ)
  rw [event_test,event_test,Finset.sum_eq_zero (s := (valid b S)ᶜ)
    (f := fun d => weight (piece (ideal A B P) b S d))
    (fun d hd => by rw [ideal_invalid A B P b S (Finset.mem_compl.mp hd),weight_zero]),
    sub_zero] at ht
  exact ht

theorem valid_mass (h : Close K (ideal A B P) ε) (b : Bit) (S : Mask) :
    1 - ε ≤ ∑ d ∈ valid b S, weight (piece K b S d) := by
  have ht := h.invalid_error b S
  have hw := h.total b S
  rw [← Finset.sum_add_sum_compl (valid b S)] at hw
  linarith

end Close
end QuantumSwitch.Accuracy.Lower.Rare
