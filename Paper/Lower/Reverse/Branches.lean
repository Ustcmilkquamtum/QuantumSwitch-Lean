import Paper.Lower.Reverse.First
import Paper.Lower.Reverse.Fresh

/-!
# Single-pair estimate after decomposing the reference tests
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X L : Register} {c : Comb T X (L.tensor T) n}
  {b : Base T (T × T) n} {v : Output c} {p t : Fin n}
  (A : Finset (Fin n))

theorem survive_before (hv : v ∈ slice c (b.before 0)) (p : Fin n)
    {m : ℕ} (hm : m ≤ p.val) :
    survive A P v m ∈ slice c (b.before p.val) := by
  induction m with
  | zero =>
    exact slice_mono (fun _ h j hj => h j (Nat.zero_le _)) hv
  | succ m ih =>
    let j : Fin n := ⟨m,lt_of_lt_of_le hm p.isLt.le⟩
    have he : survive A P v j.val ∈ slice c (b.before p.val) := ih (Nat.le_of_succ_le hm)
    change survive A P v (j.val+1) ∈ _
    rw [survive_next]
    split
    · exact Submodule.sub_mem _ he (P_before (show j < p from hm) he)
    · exact he

theorem first_released (hp : b.family p = replaced T)
    (hv : v ∈ slice c (b.before 0)) :
    first A P v p ∈ slice c (released b p) :=
  P_released (slice_released hp (survive_before A hv p le_rfl))

section

variable {D G : Type} [DecidableEq D] [Fintype D] [Fintype G] (w : Wave n D G)

theorem repeat_weight (ht : t ∉ A) (htp : t < p) {j : Fin n} (hj : j ∈ A) (hjp : j < p) :
    weight (Q p t (R t (P p (first A P w j)))) =
      (Fintype.card D : ℝ)⁻¹ ^ 2 * weight (Q p t (R t (first A P w j))) := by
  have hne : t ≠ j := fun h => ht (h.symm ▸ hj)
  rw [RP, QP htp.ne]
  apply P_transfer hjp.ne
  rw [← QP hne, ← RP, first_fixed A P P_proj]

theorem repeat_sum (ht : t ∉ A) (htp : t < p) :
    weight (∑ j ∈ A.filter (· < p), Q p t (R t (P p (first A P w j)))) ≤
      (A.card : ℝ) * (Fintype.card D : ℝ)⁻¹ ^ 2 *
      ∑ j ∈ A, weight (Q p t (R t (first A P w j))) := by
  refine (weight_sum_le _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul
  · exact_mod_cast Finset.card_filter_le _ _
  · rw [Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj =>
      repeat_weight A w ht htp (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (weight_nonneg _))
  · exact Finset.sum_nonneg fun _ _ => weight_nonneg _
  · positivity

end

theorem pair_bound (hp : b.family p = replaced T)
    (hv : v ∈ slice c (b.before 0)) (ht : t ∉ A) (htp : t < p) :
    weight (Q p t (R t (P p v))) ≤
      2 * ((Fintype.card T : ℝ)⁻¹ ^ 2 * weight (first A P v p) +
      (A.card : ℝ) * (Fintype.card T : ℝ)⁻¹ ^ 2 *
        ∑ j ∈ A, weight (Q p t (R t (first A P v j)))) := by
  rw [split_first A P v p, map_add, map_add, map_sum, map_sum]
  exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (fresh_pair htp (first_released A hp hv)) (repeat_sum A v ht htp))
    (by norm_num))

end

end QuantumSwitch.Paper.Lower.Reverse
