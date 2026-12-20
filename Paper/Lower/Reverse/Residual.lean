import Paper.Lower.Reverse.ShortRows
import Paper.Lower.Reverse.Marginal
import Paper.Lower.Reverse.Tail
import Paper.Lower.Reverse.First

/-!
# High-row mass after postselection by the chronological reference tests
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix Young

variable {n : ℕ} {D G : Type} [Fintype D] [DecidableEq D]

def listed (I : Finset (Fin n)) : Fin I.card ↪ Site n :=
  halves (I.orderEmbOfFin rfl)

theorem listed_mem (I : Finset (Fin n)) (i : Fin I.card) :
    I.orderEmbOfFin rfl i ∈ I := I.orderEmbOfFin_mem rfl i

theorem listed_sum (I : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i : Fin I.card, f (I.orderEmbOfFin rfl i) = ∑ p ∈ I, f p := by
  refine Finset.sum_bij (fun i _ => I.orderEmbOfFin rfl i)
    (fun i _ => listed_mem I i) (fun _ _ _ _ h => (I.orderEmbOfFin rfl).injective h) ?_
    (fun _ _ => rfl)
  intro p hp
  have he : p ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨i,rfl⟩ := he
  exact ⟨i,Finset.mem_univ _,rfl⟩

/-- Projection onto sectors of width larger than 32d on list I. -/
def tail (I : Finset (Fin n)) : Module.End ℂ (Wave n D G) :=
  (ports (listed I)).act (excess D I.card)

theorem tail_P (I : Finset (Fin n)) (p : Fin n) (v : Wave n D G) :
    tail I (P p v) = P p (tail I v) :=
  ports_link (listed I) (by simp [listed,half,ref]) (by simp [listed,half,stored]) _ _

theorem tail_R (I : Finset (Fin n)) {t : Fin n} (ht : t ∉ I) (v : Wave n D G) :
    tail I (R t v) = R t (tail I v) := by
  refine ports_link (listed I) ?_ (by simp [listed,half,target]) _ _
  intro i
  have hne : I.orderEmbOfFin rfl i ≠ t := fun h => ht (h ▸ listed_mem I i)
  simpa [listed, half] using hne

variable [Fintype G] [Nonempty D]

theorem list_collective (I : Finset (Fin n)) (z : Site n)
    (hz : ∀ p ∈ I, half p ≠ z) (v : Wave n D G) :
    ∑ p ∈ I, weight (link (half p) z v) ≤
      66 * weight v + 2 * (I.card : ℝ) * weight (tail I v) := by
  have h : ∀ i, listed I i ≠ z := fun i => hz _ (listed_mem I i)
  rw [← listed_sum]
  refine le_trans ?_ (collective (listed I) h v)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg weight (link_symm (h i) v))

section Comb

variable {T X L : Register} [Nonempty T] {c : Comb T X (L.tensor T) n}
  {b : Base T (T × T) n} {v : Output c}

theorem tail_bound (I : Finset (Fin n)) (hI : I.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ I, b.family i = replaced T) (hv : v ∈ slice c (b.before 0)) :
    (Fintype.card T : ℝ) ^ 4 * weight (tail I v) ≤ weight v := by
  have hp : Projector (tail I : Module.End ℂ (Output c)) :=
    Block.projector _ excess_adj excess_square
  have h : ∀ i, b.family (I.orderEmbOfFin rfl i) = replaced T :=
    fun i => he _ (listed_mem I i)
  have hh := product_marginal hv _ h (excess T I.card)
  change overlap v (tail I v) = _ at hh
  rw [hp.expectation] at hh
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hh
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _),
    norm_mul, norm_pow, norm_inv, Complex.norm_natCast] at hnorm
  rw [hnorm, ← mul_assoc]
  have hd : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine le_trans (mul_le_mul_of_nonneg_right (trace_fourth T I.card hI)
    (mul_nonneg (by positivity) (weight_nonneg v))) ?_
  rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul]

theorem tail_selected (A I : Finset (Fin n)) (hI : I.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ I, b.family i = replaced T) (hv : v ∈ slice c (b.before 0))
    {k : ℝ} (hk' : k ≤ (Fintype.card T : ℝ)^4) :
    k * ∑ j ∈ A, weight (tail I (first A P v j)) ≤ weight v := by
  refine le_trans ?_ (tail_bound I hI he hv)
  refine mul_le_mul hk' ?_ (Finset.sum_nonneg fun _ _ => weight_nonneg _) (by positivity)
  exact first_linear_sum A P P_proj (tail I) (fun j _ => tail_P I j) v

end Comb

end

end QuantumSwitch.Paper.Lower.Reverse
