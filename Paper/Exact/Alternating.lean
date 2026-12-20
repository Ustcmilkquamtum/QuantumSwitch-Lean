import Paper.Exact.Qubit
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The shared SWITCH coefficient (Supplement S2.C)

The difference of the control blocks is a bilinear map. On unitary pairs
it is a multiple of the commutator. The scalar can be fixed uniformly,
using a three-dimensional traceless basis and its pairwise sums.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open scoped Matrix

abbrev Form (V : Type*) [AddCommMonoid V] [Module ℂ V] := Q →ₗ[ℂ] Q →ₗ[ℂ] V

def liftForm {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] [Module ℂ V] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (G : Form V) : Form W :=
  LinearMap.mk₂ ℂ (fun X Y => L (G X Y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

@[simp] theorem liftForm_apply {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ V] [Module ℂ W] (L : V →ₗ[ℂ] W) (G : Form V) (X Y : Q) :
    liftForm L G X Y = L (G X Y) := rfl

def commutator : Form Q :=
  LinearMap.mk₂ ℂ bracket bracket_add_left
    (by intros; simp [bracket, smul_sub])
    bracket_add_right
    (by intros; simp [bracket, smul_sub])

@[simp] theorem commutator_apply (X Y : Q) : commutator X Y = bracket X Y := rfl

/-- The pointwise constraint, with no assumption about regularity of the multiplier. -/
def PointwiseBracket (D : Form Q) : Prop :=
  ∀ X Y : Q, Probe X → Probe Y → ∃ e : ℂ, D X Y = e • bracket X Y

namespace PointwiseBracket

variable {D : Form Q} (h : PointwiseBracket D)

include h

theorem self {X : Q} (hX : Probe X) : D X X = 0 := by
  obtain ⟨e, he⟩ := h X X hX hX
  simpa using he

theorem skew (i j : Fin 3) : D (axis i) (axis j) = -D (axis j) (axis i) := by
  by_cases hi : i = j
  · subst j
    rw [h.self (probe_axis i), neg_zero]
  have hs := h.self (probe_axis_add hi)
  simp only [map_add, LinearMap.add_apply, h.self (probe_axis i),
    h.self (probe_axis j), zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)

omit h in
/-- With one axis fixed, projecting the sum test onto the third direction
identifies its multiplier with that of the first term. -/
private theorem project_sum {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {e a c : ℂ} (he : D (axis i) (axis j) = e • bracket (axis i) (axis j))
    (ha : D (axis i) (axis k) = a • bracket (axis i) (axis k))
    (hc : D (axis i) (axis j + axis k) = c • bracket (axis i) (axis j + axis k)) :
    e = c := by
  rw [map_add, he, ha, bracket_add_right] at hc
  have eq := congrArg (coord k) hc
  simp only [map_add, map_smul, smul_eq_mul, coord_bracket_right, mul_zero, add_zero] at eq
  exact mul_right_cancel₀ (coord_bracket_ne hij hik hjk) eq

private theorem same_row {i j : Fin 3} (hij : i ≠ j) {e : ℂ}
    (he : D (axis i) (axis j) = e • bracket (axis i) (axis j)) (k : Fin 3) :
    D (axis i) (axis k) = e • bracket (axis i) (axis k) := by
  by_cases hik : i = k
  · subst k
    simp [h.self (probe_axis i)]
  by_cases hjk : j = k
  · subst k
    exact he
  obtain ⟨a, ha⟩ := h _ _ (probe_axis i) (probe_axis k)
  obtain ⟨c, hc⟩ := h _ _ (probe_axis i) (probe_axis_add hjk)
  have hec : e = c := project_sum hij hik hjk he ha hc
  have hac : a = c := project_sum hik hij (Ne.symm hjk) ha he (by rw [add_comm]; exact hc)
  rw [ha, hec, hac]

private theorem on_axes : ∃ e : ℂ,
    ∀ i j, D (axis i) (axis j) = e • bracket (axis i) (axis j) := by
  obtain ⟨e, he⟩ := h _ _ (probe_axis 0) (probe_axis 1)
  have row := h.same_row (by decide : (0 : Fin 3) ≠ 1) he
  refine ⟨e, ?_⟩
  intro i j
  by_cases hi : i = 0
  · subst i
    exact row j
  have reverse : D (axis i) (axis 0) = e • bracket (axis i) (axis 0) := by
    rw [h.skew i 0, row i, bracket_flip (axis 0) (axis i), smul_neg]
  exact h.same_row hi reverse j

/-- The SWITCH coefficient in a physical vector does not depend on the
filling of either slot. This is the global-switch-coefficient identity. -/
theorem constant : ∃ e : ℂ, ∀ X Y : Q, D X Y = e • bracket X Y := by
  obtain ⟨e, he⟩ := h.on_axes
  have hc : D = e • commutator := by
    apply axis_ext
    · apply axis_ext
      · simp [h.self probe_one]
      · intro i
        obtain ⟨c, hc⟩ := h _ _ probe_one (probe_axis i)
        simp [hc]
    · intro i
      apply axis_ext
      · obtain ⟨c, hc⟩ := h _ _ (probe_axis i) probe_one
        simp [hc]
      · intro j
        simp [he]
  exact ⟨e, by intro X Y; rw [hc]; rfl⟩

end PointwiseBracket
end QuantumSwitch.Paper.Exact
