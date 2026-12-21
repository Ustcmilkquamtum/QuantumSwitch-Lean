import Accuracy.Optimal.Moderate.Colored

/-! # First Bell-score bound on an arbitrary previously marked vector -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

open Gaussian
variable {e : M.Event} {R : ℕ} {a c : ℝ}

def limit (R : ℕ) := 2048*R-1

def factor (k R : ℕ) := ((k : ℝ) + limit R) / k

theorem factor_pos (k R : ℕ) : 0 ≤ factor k R := by unfold factor; positivity

variable [NeZero k]

theorem limit_pos (hR : k ≤ R) : 0 < limit R := by
  have hk := NeZero.pos k
  unfold limit
  omega

theorem Cost.loss (h : Cost E e R F a) (hR : k ≤ R) :
    ∑ i, xLoss (E.selected e i) (limit R) (displayAt E i F) ≤
      Real.exp (-(k : ℝ)) * a := by
  let H := 2048 * R
  have hh : 0 < H := Nat.mul_pos (by norm_num) ((NeZero.pos _).trans_le hR)
  have hc : 0 ≤ rowFactor k H :=
    mul_nonneg (symDimension_pos (NeZero.pos k) H).le (Real.exp_pos _).le
  obtain ⟨L⟩ := rowRule_exists (Fin k) n
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right
    ((weight_nonneg _).trans (h 0 (by simp [lengthSq]))) (Real.exp_pos _)
  refine le_trans (Finset.sum_le_sum fun i _ => row_charge L hh (E.selected e i)
    (E.part i (F E))) ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have he (j : Fin L.size) :
      ∑ i, L.weight j * weight (paint (E.selected e i) (tint (L.sample j)) (E.part i (F E))) ≤
        L.weight j * (Real.exp (6 * (1/4) * R) * a) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (L.weight_nonneg j)
    have hv := h _ (L.unit j).le
    rw [E.split_weight] at hv
    exact hv
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => he j) hc) ?_
  rw [← Finset.sum_mul,L.weight_sum,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (equal_split_tail hR) ha

theorem first_score (J : Finset (Fin n)) (h : Cost E e R F a) (hR : k ≤ R) :
    ∑ t ∈ J, weight (firstBell e t F E) ≤
      2 * (factor k R * weight (F E) + n * (Real.exp (-(k : ℝ)) * a)) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun _ _ _ => weight_nonneg _)) ?_
  simp only [display_weight E (firstBell e _ F),display_weight E F]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.loss hR) (by positivity))) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  let I := E.selected e r
  let v := displayAt E r F
  have hz (i : Fin I.card) : xs I i ≠ ref := by simp [xs,stored,ref]
  have he : (site ref).act ((1 : CMatrix (Fin k)) * (1 : CMatrix (Fin k))ᴴ) v = v := by
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]
  have hx := link_estimate (xs I) hz (iso_id _) (limit_pos hR) v he
  have hh (t : Fin n) : weight (displayAt E r (firstBell e t F)) =
      if t ∈ I then weight (P t v) else 0 := by
    rw [display_firstBell]
    split <;> simp [*,v]
  simp only [hh,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← sum_inside]
  simp only [Fintype.card_fin] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _))) (by norm_num))
  exact_mod_cast show I.card ≤ n from by simpa using I.card_le_univ

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
