import Accuracy.Lower.Frame.Margin
import QuantumSwitch.Gaussian.WirtingerBasic

/-!
# Differentiating a metric word

Only a slot with colour zero on the left and one on the right
contributes to this Wirtinger derivative. Reset labels and conjugate
entries make zero contribution.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian
open scoped ComplexConjugate

variable {h k : ℕ}

theorem sampled_entry (x : Sample h k) (p : Pair h) (s : Pair k) :
    sampled x p s = (scale k : ℂ) * x (p,s) := rfl

theorem sampled_regular (p : Pair h) (s : Pair k) :
    ContDiff ℝ 1 (fun x : Sample h k => sampled x p s) := by
  simp only [sampled_entry]
  fun_prop

theorem sampled_conj_regular (p : Pair h) (s : Pair k) :
    ContDiff ℝ 1 (fun x : Sample h k => conj (sampled x p s)) :=
  Complex.conjCLE.contDiff.comp (sampled_regular p s)

theorem wir_sampled (p u : Pair h) (s r : Pair k) (x : Sample h k) :
    wir (p,s) (fun y => sampled y u r) x =
      (scale k : ℂ) * (if (u,r) = (p,s) then 1 else 0) := by
  simp only [sampled_entry]
  rw [wir_const_mul _ _ (by fun_prop),wir_apply]

theorem wir_sampled_conj (p u : Pair h) (s r : Pair k) (x : Sample h k) :
    wir (p,s) (fun y => conj (sampled y u r)) x = 0 := by
  simp only [sampled_entry,map_mul]
  rw [wir_const_mul _ _ (by fun_prop),wir_conj_apply,mul_zero]

theorem pad_off (hk : h ≤ k) {u : Pair k} (hu : u ∉ Set.range (pairs hk)) (r : Pair k)
    (X : BlockArray h k) : pad hk X u r = 0 := by
  have he (p : Pair h) : pairs hk p ≠ u := fun h => hu ⟨p,h⟩
  simp [pad,Matrix.mul_apply,inject,he]

theorem pad_regular (hk : h ≤ k) (u r : Pair k) :
    ContDiff ℝ 1 (fun x : Sample h k => pad hk (sampled x) u r) := by
  by_cases hu : u ∈ Set.range (pairs hk)
  · obtain ⟨p,rfl⟩ := hu
    simp only [pad_row]
    exact sampled_regular p r
  · simp only [pad_off hk hu]
    exact contDiff_const

theorem wir_pad (hk : h ≤ k) (p : Pair h) (s u r : Pair k) (x : Sample h k) :
    wir (p,s) (fun y => pad hk (sampled y) u r) x =
      (scale k : ℂ) * (if pairs hk p = u ∧ s = r then 1 else 0) := by
  by_cases hu : u ∈ Set.range (pairs hk)
  · obtain ⟨v,rfl⟩ := hu
    simp [pad_row,wir_sampled,eq_comm]
  · have he : pairs hk p ≠ u := fun h => hu ⟨p,h⟩
    simp [pad_off hk hu,he]

theorem wir_pad_conj (hk : h ≤ k) (p : Pair h) (s u r : Pair k) (x : Sample h k) :
    wir (p,s) (fun y => conj (pad hk (sampled y) u r)) x = 0 := by
  by_cases hu : u ∈ Set.range (pairs hk)
  · obtain ⟨v,rfl⟩ := hu
    simp only [pad_row,wir_sampled_conj]
  · simp [pad_off hk hu]

theorem metric_regular (hk : h ≤ k) (i j : Private k) :
    ContDiff ℝ 1 (fun x : Sample h k => metric (pad hk (sampled x)) i j) := by
  rcases i with ⟨a,u,r⟩|i <;> rcases j with ⟨b,v,s⟩|j
  · fin_cases a <;> fin_cases b <;> simp [metric,rawMetric]
    all_goals first | exact contDiff_const | exact pad_regular hk _ _ |
      exact Complex.conjCLE.contDiff.comp (pad_regular hk _ _)
  all_goals
    simp only [metric,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
    exact contDiff_const

theorem wir_metric (hk : h ≤ k) (p : Pair h) (s : Pair k) (i j : Private k)
    (x : Sample h k) :
    wir (p,s) (fun y => metric (pad hk (sampled y)) i j) x =
      (scale k : ℂ) * insertion (pairs hk p) s i j := by
  rcases i with ⟨a,u,r⟩|i <;> rcases j with ⟨b,v,t⟩|j
  · fin_cases a <;> fin_cases b <;>
      simp [metric,rawMetric,insertion,Matrix.single_apply,wir_pad,wir_pad_conj,
        Prod.ext_iff,and_assoc,and_left_comm]
  all_goals simp [metric,insertion]

theorem Word.regular (a : Word k) (hk : h ≤ k) :
    ContDiff ℝ 1 (fun x : Sample h k => a.value (pad hk (sampled x))) := by
  unfold Word.value path
  exact contDiff_prod (fun _ _ => metric_regular hk _ _)

theorem Word.wirtinger (a : Word k) (hk : h ≤ k) (p : Pair h) (s : Pair k)
    (x : Sample h k) :
    wir (p,s) (fun y => a.value (pad hk (sampled y))) x =
      (scale k : ℂ) * a.diff (pad hk (sampled x)) (pairs hk p) s := by
  unfold Word.value path Word.diff variation
  rw [wir_prod _ a.slots (F := fun j y => metric (pad hk (sampled y)) (a.h j) (a.g j))
    (fun j _ => (metric_regular hk _ _).differentiable (by simp) x),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [wir_metric,selected_erase hj,path,mul_assoc]

end QuantumSwitch.Accuracy.Lower.Frame
