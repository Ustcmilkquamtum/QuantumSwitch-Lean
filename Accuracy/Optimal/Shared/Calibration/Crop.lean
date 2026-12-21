import Accuracy.Optimal.Shared.Calibration.Energy

/-! # Removing at most a prescribed number of high-energy directions -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k : ℕ} {P Q : CMatrix (Fin k)} {A : CMatrix (Pair k)} {c t τ : ℝ}

def SmallRight (A : CMatrix (Pair k)) (t : ℝ) : Prop :=
  ∀ x y : VecK k, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖action A (pair x y)‖ ≤ t

theorem action_mul {T : Type} [Fintype T] [DecidableEq T] (M N : CMatrix T) (x : Vec T) :
    action (M*N) x = action M (action N x) := by
  rw [action_apply,← Matrix.mulVec_mulVec]
  rfl

theorem SmallRight.leg (h : SmallRight A t) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : SmallRight (A*(P ⊗ₖ Q)) t := by
  intro x y hx hy
  rw [action_mul,pair_action]
  exact h _ _ (action_contraction (projection_norm hp) hx)
    (action_contraction (projection_norm hq) hy)

theorem small_right_of_energy (hp : IsStarProjection P) (ht : 0 ≤ τ)
    (h : ∀ v, energy A (axis (P *ᵥ v)) ≤ τ^2) :
    SmallRight (A*flank false P) τ := by
  intro x y hx hy
  let D := axis (P *ᵥ x.ofLp)
  have he : action D (action P x) = action P x := by
    rw [action_apply,action_apply]
    change WithLp.toLp 2 (axis (P *ᵥ x.ofLp) *ᵥ P *ᵥ x.ofLp) = _
    rw [axis_fixed]
  have hd : ‖A * flank false D‖ ≤ τ :=
    (op_le_hs _).trans (le_of_sq_le_sq (h x.ofLp) ht)
  have hz : ‖action (flank false P) (pair x y)‖ ≤ 1 :=
    action_contraction (projection_norm (leg_projection hp)) (pair_le hx hy)
  have hl : action (flank false D) (action (flank false P) (pair x y)) =
      action (flank false P) (pair x y) := by
    simp only [flank,Bool.false_eq_true,ite_false,pair_action,he]
    simp [action_apply]
  rw [action_mul,← hl,← action_mul]
  exact ((action (A * flank false D)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hd)

theorem crop_raw {m : ℕ} (hp : IsStarProjection P) (ht : 0 < τ)
    (h : hs A^2 < (m+1)*τ^2) :
    ∃ Q, IsStarProjection Q ∧ P*Q = Q ∧ Q.rank ≤ m ∧ SmallRight (A*flank false (P-Q)) τ := by
  by_contra! hn
  have hi (i : ℕ) (hi : i ≤ m+1) :
      ∃ Q, IsStarProjection Q ∧ P*Q = Q ∧ Q.rank ≤ i ∧ i*τ^2 ≤ energy A Q := by
    induction i with
    | zero =>
      exact ⟨0,IsStarProjection.zero _,Matrix.mul_zero _,by simp,
        by rw [Nat.cast_zero,zero_mul]; exact sq_nonneg _⟩
    | succ i ih =>
      obtain ⟨Q,hq,he,hr,hg⟩ := ih (by omega)
      have hx : ¬ ∀ v, energy A (axis ((P-Q) *ᵥ v)) ≤ τ^2 :=
        fun hv => hn Q hq he (hr.trans (by omega))
          (small_right_of_energy (offset_projection hp hq he) ht.le hv)
      obtain ⟨v,hv⟩ := not_forall.mp hx
      obtain ⟨hp',_,_,hd⟩ := independent_leg hp hq he v
      refine ⟨_,hd,by rw [Matrix.mul_add,he,hp'],
        (rank_sum_le _ _).trans (Nat.add_le_add hr (axis_rank _)),?_⟩
      rw [energy_add _ hq (axis_proj _) hd,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add hg (le_of_not_ge hv)
  obtain ⟨Q,hq,_,_,hh⟩ := hi (m+1) le_rfl
  rw [Nat.cast_succ] at hh
  exact h.not_ge (hh.trans (energy_le _ hq))

theorem crop [NeZero k] (hp : IsStarProjection P) (hc : 0 < c) (ht : 0 < t)
    (h : hs A ≤ t) :
    ∃ Q, IsStarProjection Q ∧ P*Q = Q ∧ Q.rank ≤ ⌊c*k⌋₊ ∧
      SmallRight (A*flank false (P-Q)) ((t / Real.sqrt c) / Real.sqrt k) := by
  have hk := NeZero.pos k
  apply crop_raw hp (by positivity)
  have he : t^2 = c*k*((t / Real.sqrt c) / Real.sqrt k)^2 := by
    rw [div_pow,div_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity)]
    field_simp
  refine (pow_le_pow_left₀ (hs_nonneg _) h 2).trans_lt (he.trans_lt ?_)
  exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
