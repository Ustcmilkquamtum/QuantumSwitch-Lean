import Paper.Lower.Flags.Marked

/-!
# Averaged reversed pairs in each direction of the schedule
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {n q : ℕ} {T X L : Register} [Nonempty T]
    (c : Comb T X (L.tensor T) n) (b : Base T (T × T) n)
    (A B : Finset (Fin n)) (z : T × X → ℂ) (l : L)
    {η : ℝ}

theorem average_card (η : ℝ) (d : ℝ) :
    ∑ s, prob η s * (9000 * (((A ∩ s).card : ℝ) + (B ∩ s).card) / d^2) =
      9000 * (η * A.card + η * B.card) / d^2 := by
  simp_rw [show ∀ (p x y : ℝ), p * (9000 * (x + y) / d^2) =
    9000 * (p*x + p*y) / d^2 from fun _ _ _ => by ring]
  rw [← Finset.sum_div,← Finset.mul_sum, Finset.sum_add_distrib,mean_card,mean_card]

theorem average_reversed (hd : Disjoint A B)
    (ha : A.card ≤ q) (hb : B.card ≤ q) (hq : q ≤ Fintype.card T ^ 2)
    (hz : weight z = 1) (h₀ : 0 < η) (h₁ : η ≤ 1) :
    ∑ s, prob η s * reversed c (marked b s).family z l (A \ s) (B \ s) ≤
      18000 * (1-η)^2 / η * q / (Fintype.card T : ℝ)^2 := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h₀)).mp
  rw [reweight c b A B z l η hd]
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (marked_score c b A B z l s hd (ha.trans hq) (hb.trans hq) hz)
      (prob_nonneg h₀.le h₁ s)
  rw [average_card] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  calc
    _ ≤ (1-η)^2 * (9000 * (η * q + η * q) / (Fintype.card T : ℝ)^2) := by gcongr
    _ = η^2 * (18000 * (1-η)^2 / η * q / (Fintype.card T : ℝ)^2) := by field_simp; ring

variable {R : Type} [Fintype R] (ι : R ↪ T × T) (W V : Matrix (T × R) T ℂ)

/-- Active calls are retained precisely on the complement of the mask. -/
def basis (s : Finset (Fin n)) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    Base T (T × T) n :=
  filled ι (A \ s) (B \ s) (all T n) hw hv

theorem active_eq (s : Finset (Fin n)) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    filling ι (A \ s) (B \ s) (all T n).family W V =
      (marked (filled ι A B (all T n) hw hv) s).family := by
  funext i
  by_cases h : i ∈ s <;> simp [filling,marked,filled,all,h]

theorem both_average (hd : Disjoint A B)
    (ha : A.card ≤ q) (hb : B.card ≤ q) (hq : q ≤ Fintype.card T ^ 2)
    (hz : weight z = 1) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h₀ : 0 < η) (h₁ : η ≤ 1) :
    let G := fun s => filling ι (A \ s) (B \ s) (all T n).family W V
    let u := 18000 * (1-η)^2 / η * q / (Fintype.card T : ℝ)^2
    (∑ s, prob η s * reversed c (G s) z l (A \ s) (B \ s)) ≤ u ∧
    (∑ s, prob η s * reversed c (G s) z l (B \ s) (A \ s)) ≤ u := by
  simp only [active_eq A B ι W V _ hw hv]
  exact ⟨average_reversed c _ A B z l hd ha hb hq hz h₀ h₁,
    average_reversed c _ B A z l hd.symm hb ha hq hz h₀ h₁⟩

end

end QuantumSwitch.Paper.Lower.Flags
