import Accuracy.Optimal.Shared.Calibration.Crop

/-! # A simultaneous update on all orientations of a single output -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k n : ℕ} {t c δ : ℝ} {A : CMatrix (Pair k)} {p : Orient (Pair k) n}
  {E H : Fin n → CMatrix (Pair k)}

theorem hs_neg (A : CMatrix (Pair k)) : hs (-A) = hs A := by
  rw [hs,map_neg,norm_neg,hs]

theorem hs_uniform (F : Fin n → CMatrix (Pair k)) (h : ∀ i, hs (F i) ≤ t) :
    hs (∑ i, F i) ≤ n*t := by
  refine (hs_sum _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

theorem SmallRight.cube {t : ℝ} (h : SmallRight A t) : CubeBound A t := by
  intro x y u v hx hy hu hv
  rw [test_inner]
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pair_le hx hy)).trans (h u v hu hv))

structure Residual (A : CMatrix (Pair k)) (E : Fin n → CMatrix (Pair k))
    (c t : ℝ) : Prop where
  fixed : ∀ d, A * E d = E d
  size : ∀ d, hs (E d) ≤ 2*n*t
  thin : ∀ d Q, IsStarProjection Q → Q.rank ≤ ⌊c*k⌋₊ → hs (E d * flank false Q) ≤ t

structure Pick (A : CMatrix (Pair k)) (E H : Fin n → CMatrix (Pair k))
    (c t : ℝ) : Prop where
  fixed : ∀ d, A * H d = H d
  size : ∀ d, hs (H d) ≤ t
  thin : ∀ d, ∃ Q, IsStarProjection Q ∧ Q.rank ≤ ⌊c*k⌋₊ ∧ H d * flank false Q = H d
  rest : ∀ d, CubeBound (E d - H d) ((2*n*t / Real.sqrt c) / Real.sqrt k)

theorem Residual.start [NeZero n] (ha : ∀ d, A * E d = E d) (he : ∀ d, hs (E d) ≤ t) :
    Residual A E c t := by
  refine ⟨ha,?_,?_⟩
  · intro d
    have h : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
    exact (he d).trans (le_mul_of_one_le_left ((hs_nonneg _).trans (he d)) (by linarith))
  intro d Q hq _
  exact (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _)
    (projection_norm (leg_projection hq))).trans (he d))

theorem Residual.pick [NeZero k] [NeZero n] (he : Residual A E c t)
    (hc : 0 < c) (ht : 0 < t) : ∃ H, Pick A E H c t := by
  have hn := NeZero.pos n
  choose Q hQ _ hr hh using fun d => crop (IsStarProjection.one _) hc
    (by positivity : 0 < 2*(n:ℝ)*t) (he.size d)
  refine ⟨fun d => E d * flank false (Q d),?_,?_,?_,?_⟩
  · intro d
    rw [← Matrix.mul_assoc,he.fixed]
  · exact fun d => he.thin d _ (hQ d) (hr d)
  · intro d
    exact ⟨Q d,hQ d,hr d,by rw [Matrix.mul_assoc,
      (leg_projection (hQ d)).isIdempotentElem.eq]⟩
  intro d
  have hi : flank false (1-Q d) = 1 - flank false (Q d) := by
    rw [← Matrix.one_kronecker_one]
    ext
    simp only [flank,Bool.false_eq_true,ite_false,Matrix.kroneckerMap_apply,
      Matrix.sub_apply,sub_mul]
  have hj := (hh d).cube
  rw [hi,Matrix.mul_sub,Matrix.mul_one] at hj
  exact hj

def sweep (p : Orient (Pair k) n) (H : Fin n → CMatrix (Pair k)) :=
  ∑ i, H i * (p i).val

def offSum (p : Orient (Pair k) n) (H : Fin n → CMatrix (Pair k)) (d : Fin n) :=
  -(∑ i, if i = d then 0 else H i * relative p i d)

theorem sweep_error (p : Orient (Pair k) n) (H : Fin n → CMatrix (Pair k)) (d : Fin n) :
    sweep p H * (p d).valᴴ = H d - offSum p H d := by
  have he : H d = ∑ i : Fin n, if i = d then H d else 0 := by simp
  rw [sweep,offSum,sub_neg_eq_add,Finset.sum_mul]
  refine Eq.trans ?_ (congrArg (· + _) he.symm)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc]
  by_cases h : i = d
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,show (p d).val * (p d).valᴴ = 1 from
      Matrix.mem_unitaryGroup_iff.mp (p d).property,Matrix.mul_one,add_zero]
  rw [ite_eq_right h,ite_eq_right h,zero_add]
  rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
