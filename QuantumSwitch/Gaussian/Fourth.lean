import QuantumSwitch.Gaussian.RadialMean
import QuantumSwitch.Gaussian.Omitted

/-! # The two contractions in the second Wishart moment -/

open MeasureTheory Matrix Finset Equiv
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

theorem bool_permutations :
    (univ : Finset (Perm Bool)) = {1, Equiv.swap true false} := by
  have h : (1 : Perm Bool) ≠ Equiv.swap true false := by
    intro he
    simpa using Equiv.congr_fun he true
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_perm]
  simp [h]

variable {I : Type} [Fintype I]

theorem fourth_integrable (a b c d : I) :
    Integrable (fun x => (conj (x a) * x b) * (conj (x c) * x d)) (standard I) := by
  have h := word_integrable (fun t : Bool => if t then a else c)
    (fun t : Bool => if t then b else d)
  simpa only [Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false,mul_mul_mul_comm] using h

theorem fourth [DecidableEq I] (a b c d : I) :
    (∫ x, (conj (x a) * x b) * (conj (x c) * x d) ∂standard I) =
      delta a b * delta c d + delta a d * delta c b := by
  have h := wick_delta (fun t : Bool => if t then a else c)
    (fun t : Bool => if t then b else d)
  rw [bool_permutations,sum_pair (show (1 : Perm Bool) ≠ Equiv.swap true false by
    intro he; simpa using Equiv.congr_fun he true)] at h
  simpa [delta,Fintype.prod_bool] using h

variable {E K : Type} [Fintype E] [Fintype K]

def contract4 (x : E × K → ℂ) (a b : K) (u v : E) : ℂ :=
  (conj (x (u,a)) * x (u,b)) * (conj (x (v,b)) * x (v,a))

theorem mean_contract4 [DecidableEq K] [DecidableEq E] (a b : K) (u v : E) :
    (∫ x, contract4 x a b u v ∂standard (E × K)) = delta a b + delta u v := by
  unfold contract4
  rw [fourth]
  by_cases h : a = b <;> by_cases g : u = v <;> simp [h,g,delta,Ne.symm]

def raw4 (x : E × K → ℂ) : ℂ := (((array x)ᴴ * array x) * ((array x)ᴴ * array x)).trace

theorem raw4_expand (x : E × K → ℂ) :
    raw4 x = ∑ a, ∑ b, ∑ u, ∑ v, contract4 x a b u v := by
  simp only [raw4,trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,array,
    Matrix.of_apply,Finset.sum_mul,Finset.mul_sum,contract4,starRingEnd_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem raw4_integrable (E K : Type) [Fintype E] [Fintype K] :
    Integrable raw4 (standard (E × K)) := by
  simp_rw [show raw4 (E := E) (K := K) =
    fun x => ∑ a, ∑ b, ∑ u, ∑ v, contract4 x a b u v from funext raw4_expand]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ =>
      fourth_integrable _ _ _ _

theorem mean_raw4 (E K : Type) [Fintype E] [Fintype K] :
    (∫ x, raw4 x ∂standard (E × K)) =
      (Fintype.card E : ℂ)^2 * Fintype.card K + Fintype.card E * (Fintype.card K : ℂ)^2 := by
  classical
  have hi (a b : K) (u v : E) :
      Integrable (fun x => contract4 x a b u v) (standard (E × K)) :=
    fourth_integrable _ _ _ _
  have hv (a b : K) (u : E) := integrable_finsetSum univ (fun v _ => hi a b u v)
  have hu (a b : K) := integrable_finsetSum univ (fun u _ => hv a b u)
  have hb (a : K) := integrable_finsetSum univ (fun b _ => hu a b)
  simp_rw [raw4_expand]
  rw [integral_finsetSum _ (fun a _ => hb a)]
  simp_rw [integral_finsetSum _ (fun b _ => hu _ b),integral_finsetSum _ (fun u _ => hv _ _ u),
    integral_finsetSum _ (fun v _ => hi _ _ _ v),mean_contract4]
  simp [sum_add_distrib,delta]
  ring

end QuantumSwitch.Gaussian
