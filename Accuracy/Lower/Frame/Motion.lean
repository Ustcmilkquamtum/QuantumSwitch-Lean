import Accuracy.Lower.Frame.Bundle
import Accuracy.Lower.Frame.SlopeRow

/-!
# Differentiating one physical occurrence

A family of variations is the simultaneous replacement of the base
amplitude on each horizontal matrix direction. We keep the same
linear combination of input histories for all directions at a slot.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

section General

variable {T X Y : Register} {n : ℕ} {E R L : Type} [Fintype E] [Fintype R] [Fintype L]
  [DecidableEq R] [DecidableEq L] {C : Comb T X Y n} {b : Base T E n}
  {s : Fin n}

omit [Fintype E] [Fintype R] [Fintype L] in
theorem atLabel_mem {p : Family T E n → Prop} {v : Space C E R → ℂ}
    (l : L) (hv : v ∈ sector C R p) :
    atLabel C E R l v ∈ sector C (L × R) p := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨A,hA,r,x,rfl⟩
    rw [atLabel_atom]
    exact atom_mem hA _ _
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

omit [Fintype E] [Fintype R] in
theorem gather_mem {p : Family T E n → Prop} {v : L → Space C E R → ℂ}
    (hv : ∀ l, v l ∈ sector C R p) :
    gather v ∈ sector C (L × R) p := by
  rw [gather_eq]
  exact Submodule.sum_mem _ (fun l _ => atLabel_mem l (hv l))

theorem row_single [Nonempty E] {u v : Space C E R → ℂ} {F : L → E → CMatrix T}
    {a : ℝ} (hF : Bound a (rowTable F)) {l : L}
    (h : (u,v) ∈ replacement C R b s (F l)) :
    weight u ≤ a * weight v := by
  let f (w : Space C E R → ℂ) (i : L) := if l = i then w else 0
  have he : ∀ i, (f u i, f v i) ∈ replacement C R b s (F i) := by
    intro i
    by_cases hi : l = i
    · subst i; simpa [f] using h
    · simp [f, hi]; exact Submodule.zero_mem _
  simpa [f, apply_ite weight] using row_estimate hF he

end General

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R : Type} [DecidableEq R] [Fintype R]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {u : Fin n}

/-- Data from a physical product rule. The replacement condition is
per occurrence and direction and retains the incoming superposition. -/
structure Motion (b : Base (Wire k) (Private k) n) (B : Location k n) (c d : Bit)
    (P : CMatrix (Pair k)) (v : Space C (Private k) R → ℂ) where
  resp : Fin n → Pair k → Space C (Private k) R → ℂ
  step : ∀ s ∈ B.slots, ∀ l, (resp s l,v) ∈
    replacement C R b s (B.G.vary B.V c d P l)

namespace Motion

variable (m : Motion b B c d P v)

omit [Fintype R] in
theorem last (hB : B.Fits b) (hz : B.G.face c d * P = 0) (hu : u ∈ B.slots) (l : Pair k) :
    m.resp u l ∈ sector C R (b.last u) := by
  refine replacement_last (m.step u hu l) ?_
  rw [hB u hu]
  exact B.G.horizontal B.V c d hz l

omit [Fintype R] in
theorem gather_last (hB : B.Fits b) (hz : B.G.face c d * P = 0) (u : Fin n) (hu : u ∈ B.slots) :
    gather (m.resp u) ∈ sector C (Block k R) (b.last u) :=
  gather_mem (m.last hB hz hu)

theorem gather_bound [NeZero k] (hp : Bound 1 P) (hu : u ∈ B.slots) :
    weight (gather (m.resp u)) ≤ (k : ℝ) * weight v := by
  rw [gather_weight]
  refine (Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    row_single (B.G.row_bound B.V c d hp) (m.step u hu l)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem gather_sum [NeZero k] (hB : B.Fits b) (hp : Bound 1 P) (hz : B.G.face c d * P = 0) :
    weight (∑ u ∈ B.slots, gather (m.resp u)) ≤ (n : ℝ) * k * weight v := by
  rw [Base.sum_last _ _ (m.gather_last hB hz)]
  refine (Finset.sum_le_sum fun u hu => m.gather_bound hp hu).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right B.card_le (mul_nonneg (by positivity) (weight_nonneg _))

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
