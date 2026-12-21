import Accuracy.Optimal.Shared.MarkedWick
import Accuracy.Optimal.Shared.GaussianChange
import Mathlib.Data.Nat.Choose.Basic
import QuantumSwitch.Channels.Words

/-! # Exact radial moments and a tangent bound for a negative tilt -/

open Equiv Matrix QIT MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] {n : ℕ}

theorem radial_power (x : T → ℂ) (n : ℕ) :
    ((lengthSq x)^n : ℝ) = (∑ u : Words n T, wordMonomial u u x : ℂ) := by
  rw [Complex.ofReal_pow,lengthSq_inner,dotProduct]
  have he := Fintype.prod_sum (fun _ : Fin n => fun i => star x i * x i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  exact he

theorem radial_power_int (T : Type) [Fintype T] (n : ℕ) :
    Integrable (fun x => (lengthSq x)^n) (standard T) := by
  have hh := integrable_finsetSum (Finset.univ : Finset (Words n T))
    (fun u _ => word_integrable' u u)
  have he : (fun x : T → ℂ => (lengthSq x)^n) =
      (fun x => (∑ u : Words n T, wordMonomial u u x).re) := by
    ext x
    rw [← radial_power,Complex.ofReal_re]
  rw [he]
  exact hh.re

theorem diagonal_marked (u : Words n T) :
    (∑ a, meanWord (Fin.cons a u) (Fin.cons a u)) =
       ((Fintype.card T : ℂ) + n) * meanWord u u := by
  classical
  simp_rw [marked_wick]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a s => delta a (u s) * meanWord u (Function.update u s a))]
  simp [delta,ite_mul,add_mul]

theorem radial_succ (x : T → ℂ) (n : ℕ) :
    ((lengthSq x)^(n+1) : ℝ) =
      (∑ u : Words n T, ∑ a : T, wordMonomial (Fin.cons a u) (Fin.cons a u) x : ℂ) := by
  rw [pow_succ',Complex.ofReal_mul,radial_power,lengthSq_inner,dotProduct,Finset.mul_sum]
  simp_rw [wordMonomial_cons,Finset.sum_mul]
  rfl

theorem radial_moment (T : Type) [Fintype T] (n : ℕ) :
    (∫ x, (lengthSq x)^n ∂standard T) = ((Fintype.card T).ascFactorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ,Nat.cast_mul,← ih]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,← integral_complex_ofReal,← integral_complex_ofReal]
    have hi (u : Words n T) : Integrable (wordMonomial u u) (standard T) :=
      word_integrable' u u
    have hj (u : Words n T) (a : T) :
        Integrable (wordMonomial (Fin.cons a u) (Fin.cons a u)) (standard T) :=
      word_integrable' _ _
    simp_rw [radial_succ _ n,radial_power _ n]
    rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun a _ => hj u a,
      integral_finsetSum _ fun u _ => hi u,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun a _ => hj u a]
    push_cast
    exact diagonal_marked u

theorem radial_moment_pos (T : Type) [Fintype T] [Nonempty T] (n : ℕ) :
    0 < ((Fintype.card T).ascFactorial n : ℝ) := by
  have hp := Fintype.card_pos (α := T)
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))

theorem negative_tilt_int (T : Type) [Fintype T] (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (-a * lengthSq x) * lengthSq x^n) (standard T) := by
  apply (radial_power_int T n).mono' (by unfold lengthSq; fun_prop)
  refine Filter.Eventually.of_forall fun x => ?_
  have hx := lengthSq_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx))

theorem negative_tilt_lower (T : Type) [Fintype T] (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a * (Fintype.card T + (n : ℝ))) * (Fintype.card T).ascFactorial n ≤
      ∫ x, Real.exp (-a * lengthSq x) * (lengthSq x)^n ∂standard T := by
  let r : ℝ := Fintype.card T + n
  let b := Real.exp (-a * r)
  have hh (x : T → ℂ) :
      (b * (1 + a * r)) * (lengthSq x)^n - (b*a) * (lengthSq x)^(n+1) ≤
        Real.exp (-a * lengthSq x) * (lengthSq x)^n := by
    have he := Real.add_one_le_exp (-a * lengthSq x + a*r)
    have hx := lengthSq_nonneg x
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ b from (Real.exp_pos _).le)
    have hid : b * Real.exp (-a * lengthSq x + a*r) = Real.exp (-a * lengthSq x) := by
      unfold b
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hid] at hb
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (pow_nonneg hx n))
    ring
  have h := integral_mono ((radial_power_int T n).const_mul _ |>.sub
    ((radial_power_int T (n+1)).const_mul _)) (negative_tilt_int T n ha) hh
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((radial_power_int T n).const_mul _)
        ((radial_power_int T (n+1)).const_mul _),integral_const_mul,integral_const_mul,
      radial_moment,radial_moment,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add] at h
  refine le_trans (le_of_eq ?_) h
  unfold b r
  ring

end QuantumSwitch.Accuracy.Optimal.Shared
