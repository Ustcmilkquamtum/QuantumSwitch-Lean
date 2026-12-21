import Accuracy.Optimal.Shared.Dark.Ordered

/-! # Equal and distinct query positions in the second derivative -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]
  (C : Comb T X Y n) (v : X × R → ℂ) (b : Base T E n)
  {k : ℕ} (D J : Changes T E n k)
  (H : Changes T E n k)

def equalTime : Space C E R → ℂ :=
  ∑ s, ∑ m : Pair k, run C v (update b.family s (H s (m.2,m.2)))

def second : Space C E R → ℂ :=
  ∑ m, ∑ s, ∑ t, run C v (update (update b.family s (D s m)) t
    (update (fun j => J j m) s (H s (m.2,m.2)) t))

theorem ordered_eq :
    ordered C v b D J = ∑ m, ∑ s, ∑ t, if s < t then
      run C v (update (update b.family s (D s m)) t (J t m)) else 0 := by
  rw [ordered,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm (f := fun s t => if s < t then
    run C v (update (update b.family s (D s m)) t (J t m)) else 0)]
  apply Finset.sum_congr rfl
  intro t _
  rw [late,← Finset.sum_filter]
  congr 1
  ext s
  simp

theorem equalTime_eq :
    equalTime C v b H = ∑ m : Pair k, ∑ s, ∑ t, if t = s then
      run C v (update b.family s (H s (m.2,m.2))) else 0 := by
  rw [equalTime,Finset.sum_comm]
  simp

theorem second_eq :
    second C v b D J H = ordered C v b D J + ordered C v b J D + equalTime C v b H := by
  rw [second,ordered_eq,ordered_eq,equalTime_eq,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  conv_rhs =>
    lhs
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy s t with h|h|h
  · simp [h,not_lt_of_ge h.le,ne_of_gt h]
  · subst t
    simp
  · simp [h,not_lt_of_ge h.le,ne_of_lt h,update_comm (ne_of_lt h)]

variable [Nonempty E] [NeZero k]
  (hv : weight v = 1)
  (hD : ∀ s, Bound (k : ℝ)⁻¹ (rowTable (D s)))
  (hzD : ∀ s m, innerStep (b.family s) (D s m) = 0)
  (hJ : ∀ s, Bound (k : ℝ)⁻¹ (rowTable (J s)))
  (hzJ : ∀ s m, innerStep (b.family s) (J s m) = 0)
  (hH : ∀ s, Bound (k : ℝ)⁻¹ (rowTable (H s)))

include hv hH in
theorem equalTime_le : weight (equalTime C v b H) ≤ ((n : ℝ)*k)^2 := by
  have hr (s : Fin n) (l : Pair k) :=
    run_replace C v b s (H s l) (A := b.family) (fun _ _ => rfl)
  have hstep (s : Fin n) : weight (∑ j, run C v (update b.family s (H s (j,j)))) ≤ 1 := by
    simpa [run_weight,hv] using diagonal_estimate (hH s) (hr s)
  unfold equalTime
  apply (weight_sum_le _ _).trans
  calc
    _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ _s : Fin n, (k : ℝ)^2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
      rw [Fintype.sum_prod_type]
      apply (weight_sum_le _ _).trans
      calc
        _ ≤ ((Finset.univ : Finset (Fin k)).card : ℝ) * ∑ _i : Fin k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hstep s) (by positivity)
        _ = _ := by simp [pow_two]
    _ = _ := by simp; ring

include hv hD hzD hJ hzJ hH in
theorem second_le : weight (second C v b D J H) ≤ (4*(n : ℝ)*k)^2 := by
  rw [second_eq]
  apply (weight_add_le _ _).trans
  have hn : (n : ℝ)^2 ≤ ((n : ℝ)*k)^2 := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (NeZero.one_le : 1 ≤ k))
  linarith only [ordered_le C v b D J hv hD hzD hJ hzJ,
    ordered_le C v b J D hv hJ hzJ hD hzD,weight_add_le (ordered C v b D J) (ordered C v b J D),
    equalTime_le C v b H hv hH,hn,sq_nonneg ((n : ℝ)*k)]

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
