import Accuracy.Optimal.Precision.Prior

/-!
# A common set for all the reshufflings of the metric

The number of tests depends only on the constant number of tags.
A k-dependent lower bound on the dimension pays for the union bound.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory Metric

namespace Prior

abbrev Index (K : ℕ) := Option (Tag K × Equiv.Perm (Fin 4))

def pack (k : ℕ) : Ix k ≃ (Fin 4 → Fin k) where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun p := ((p 0,p 1),(p 2,p 3))
  left_inv _ := rfl
  right_inv p := by funext j; fin_cases j <;> rfl

def shuffle (k : ℕ) (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Ix k) :=
  ((pack k).trans (Equiv.arrowCongr p.symm (Equiv.refl (Fin k)))).trans (pack k).symm

def grid (O : Angles k K) : Index K → Point k → Point k
  | none => id
  | some (a,p) => view (O a.1) (O a.2) (shuffle k p)

theorem grid_standard (O : Angles k K) (i : Index K) :
    MeasurePreserving (grid O i) (standard (Ix k)) (standard (Ix k)) := by
  rcases i with _|⟨a,p⟩
  · exact MeasurePreserving.id _
  · exact view_standard _ _ _

def region (O : Angles k K) (t : ℝ) : Set (Point k) :=
  {x | ∀ i, ‖Gaussian.array (grid O i x)‖ ≤ t}

theorem above (k : ℕ) [NeZero k] :
    (standard (Ix k)).real {x | 16 * (k:ℝ) < ‖Gaussian.array x‖} ≤ 1 / (2*k) := by
  have hk : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  have hh : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  rw [show 16 * (k:ℝ) = 2*(8*k) by ring]
  refine (Gaussian.op_tail (Pair k) (Pair k) (by positivity : 0 ≤ 8*(k:ℝ))).trans ?_
  have ha : (9:ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp 9]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  refine (Real.exp_le_exp.mpr (show _ ≤ -(2 * (k:ℝ)) by
    simp only [Pair,Fintype.card_prod,Fintype.card_fin]
    push_cast
    nlinarith only [hk,mul_le_mul_of_nonneg_right hk hh.le])).trans ?_
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (2*(k:ℝ))])

theorem good [NeZero k] (O : Angles k K) (hk : Fintype.card (Index K) ≤ k) :
    (standard (Ix k)).real (region O (16*k))ᶜ ≤ 1/2 := by
  let bad := {x : Point k | 16*(k:ℝ) < ‖Gaussian.array x‖}
  have hs : MeasurableSet bad := measurableSet_lt measurable_const array_continuous.norm.measurable
  refine (union_bound (s := Finset.univ) (fun i => grid O i ⁻¹' bad) ?_
    (fun i _ => (Gaussian.pull (grid_standard O i) hs).le.trans (above k))).trans ?_
  · exact fun x hm hn => hn (fun i => le_of_not_gt (hm i (Finset.mem_univ _)))
  · rw [Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans ?_
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    apply le_of_eq
    field_simp

theorem grow (O : Angles k K) {x y : Point k} (hy : y ∈ region O (16*k))
    (hd : dist (euclid x) (euclid y) ≤ (k:ℝ)/4) : x ∈ region O (32*k) := by
  intro i
  have ht : ‖Gaussian.array (grid O i x) - Gaussian.array (grid O i y)‖ ≤
      dist (euclid x) (euclid y) := by
    rcases i with _|⟨a,p⟩
    · exact Bound.norm_le ((hs_bound _).mono (hs_distance x y).le) dist_nonneg
    · exact view_distance _ _ _ _ _
  have hu := norm_add_le (Gaussian.array (grid O i x) - Gaussian.array (grid O i y))
    (Gaussian.array (grid O i y))
  rw [sub_add_cancel] at hu
  linarith only [ht,hu,hd,hy i,Nat.cast_nonneg k (α := ℝ)]

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
