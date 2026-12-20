import Paper.Exact.Alternating

/-!
# The three residual paths (Supplement S2.C)

The traceless output of the remaining common block lies in the span of
the two input directions. A finite set of noncommuting tests determines
all off-diagonal coefficients. Subtracting them and testing at two sums
with exactly one generator in common then determines the diagonal too.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

/-- The traceless part of the output is in the plane of the inputs. -/
def Plane (X Y Z : Q) : Prop :=
  ∃ b c : ℂ, ∀ t, coord t Z = b * coord t X + c * coord t Y

theorem Plane.flip {X Y Z : Q} (hp : Plane X Y Z) : Plane Y X Z := by
  obtain ⟨a, b, h⟩ := hp
  exact ⟨b, a, fun t => (h t).trans (add_comm _ _)⟩

theorem Plane.sub {X Y Z : Q} (hp : Plane X Y Z) (b c : ℂ) :
    Plane X Y (Z - b • X - c • Y) := by
  obtain ⟨r, s, h⟩ := hp
  refine ⟨r - b, s - c, ?_⟩
  intro t
  simp only [map_sub, map_smul, smul_eq_mul, h]
  ring

theorem Plane.outside {X Y Z : Q} (hp : Plane X Y Z)
    {t : Fin 3} (hx : coord t X = 0) (hy : coord t Y = 0) : coord t Z = 0 := by
  obtain ⟨r, s, h⟩ := hp
  simp [h t, hx, hy]

/-- Only these cases of the support test are needed. -/
structure PlaneTests (H : Form Q) : Prop where
  first : ∀ X, Probe X → Plane X 1 (H X 1)
  second : ∀ Y, Probe Y → Plane 1 Y (H 1 Y)
  diag : ∀ i, Plane (axis i) (axis i) (H (axis i) (axis i))
  pairs : ∀ X Y, Probe X → Probe Y → bracket X Y ≠ 0 → Plane X Y (H X Y)

def removePaths (H : Form Q) (b c : Q →ₗ[ℂ] ℂ) : Form Q :=
  LinearMap.mk₂ ℂ (fun X Y => H X Y - b Y • X - c X • Y)
    (by intros; simp only [map_add, LinearMap.add_apply, smul_add, add_smul, add_sub_add_comm])
    (by intros; simp [smul_sub, smul_smul, mul_comm])
    (by intros; simp only [map_add, add_smul, smul_add, add_sub_add_comm])
    (by intros; simp [smul_sub, smul_smul, mul_comm])

@[simp] theorem removePaths_apply (H : Form Q) (b c : Q →ₗ[ℂ] ℂ) (X Y : Q) :
    removePaths H b c X Y = H X Y - b Y • X - c X • Y := rfl

theorem bracket_axis_add_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bracket (axis i + axis j) (axis k) ≠ 0 := by
  intro h
  have eq := congrArg (coord j) h
  rw [bracket_add_left, map_add, coord_bracket_left, add_zero, map_zero] at eq
  exact coord_bracket_ne hik hij hjk.symm eq

theorem bracket_add_add_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bracket (axis i + axis j) (axis i + axis k) ≠ 0 := by
  intro h
  have eq := congrArg (coord i) h
  simp only [bracket_add_left, bracket_add_right, map_add, coord_bracket_left,
    coord_bracket_right, map_zero, zero_add] at eq
  exact coord_bracket_ne hjk (Ne.symm hij) hik.symm eq

namespace PlaneTests

variable {H : Form Q} (h : PlaneTests H)

include h

theorem flip : PlaneTests H.flip where
  first _ hX := (h.second _ hX).flip
  second _ hY := (h.first _ hY).flip
  diag i := h.diag i
  pairs X Y hX hY hne := (h.pairs Y X hY hX (by rw [bracket_flip]; exact neg_ne_zero.mpr hne)).flip

theorem remove (b c : Q →ₗ[ℂ] ℂ) : PlaneTests (removePaths H b c) where
  first X hX := (h.first X hX).sub _ _
  second Y hY := (h.second Y hY).sub _ _
  diag i := (h.diag i).sub _ _
  pairs X Y hX hY hne := (h.pairs X Y hX hY hne).sub _ _

theorem axes {i j : Fin 3} (hij : i ≠ j) :
    Plane (axis i) (axis j) (H (axis i) (axis j)) :=
  h.pairs _ _ (probe_axis i) (probe_axis j) (bracket_axis_ne hij)

theorem first_equal (i j : Fin 3) :
    coord i (H (axis i) 1) = coord j (H (axis j) 1) := by
  by_cases hij : i = j
  · subst j
    rfl
  have h0 : coord i (H (axis j) 1) = 0 :=
    (h.first _ (probe_axis j)).outside (by simp [hij]) (coord_one i)
  have h1 : coord j (H (axis i) 1) = 0 :=
    (h.first _ (probe_axis i)).outside (by simp [(Ne.symm hij)]) (coord_one j)
  obtain ⟨r, s, hs⟩ := h.first _ (probe_axis_add hij)
  have ei := hs i
  have ej := hs j
  simp [h0, h1, hij, (Ne.symm hij)] at ei ej
  exact ei.trans ej.symm

theorem mixed_equal {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) :
    coord i (H (axis i) (axis k)) = coord j (H (axis j) (axis k)) := by
  by_cases hij : i = j
  · subst j
    rfl
  have h0 : coord i (H (axis j) (axis k)) = 0 :=
    (h.axes hjk).outside (by simp [hij]) (by simp [hik])
  have h1 : coord j (H (axis i) (axis k)) = 0 :=
    (h.axes hik).outside (by simp [(Ne.symm hij)]) (by simp [hjk])
  obtain ⟨r, s, hs⟩ := h.pairs _ _ (probe_axis_add hij) (probe_axis k)
    (bracket_axis_add_ne hij hik hjk)
  have ei := hs i
  have ej := hs j
  simp [h0, h1, hij, (Ne.symm hij), hik, hjk] at ei ej
  exact ei.trans ej.symm

/-- The coefficient of the first path is a fixed linear form in the
second slot. -/
theorem getFirst : ∃ b : Q →ₗ[ℂ] ℂ,
    (∀ i, coord i (H (axis i) 1) = b 1) ∧
    (∀ i j, i ≠ j → coord i (H (axis i) (axis j)) = b (axis j)) := by
  have other : ∀ j : Fin 3, ∃ i, i ≠ j := by intro j; fin_cases j <;> decide
  choose u hu using other
  refine ⟨qForm (coord 0 (H (axis 0) 1)) (fun k => coord (u k) (H (axis (u k)) (axis k))),
    ?_, ?_⟩
  · intro i
    rw [qForm_one, h.first_equal i 0]
  · intro i j hij
    rw [qForm_axis, h.mixed_equal hij (hu j)]

private theorem diag_zero (off : ∀ i j, i ≠ j → ∀ t, coord t (H (axis i) (axis j)) = 0)
    (i t : Fin 3) : coord t (H (axis i) (axis i)) = 0 := by
  have hz (u : Fin 3) (hui : u ≠ i) : coord u (H (axis i) (axis i)) = 0 :=
    (h.diag i).outside (by simp [hui]) (by simp [hui])
  by_cases hti : t = i
  · subst t
    obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := by fin_cases i <;> decide
    obtain ⟨k, hik, hjk⟩ := exists_third hij
    obtain ⟨r, s, hp⟩ := h.pairs _ _ (probe_axis_add hij) (probe_axis_add hik)
      (bracket_add_add_ne hij hik hjk)
    have red (u : Fin 3) :
        coord u (H (axis i) (axis i)) =
          r * coord u (axis i + axis j) + s * coord u (axis i + axis k) := by
      simpa only [map_add, LinearMap.add_apply, off i k hik, off j i (Ne.symm hij), off j k hjk,
        add_zero, zero_add] using hp u
    have er := red j
    have es := red k
    simp [hz j (Ne.symm hij), hz k hik.symm, (Ne.symm hij), hik.symm, hjk, hjk.symm] at er es
    simp [red i, ← er, ← es]
  exact hz t hti

theorem normal : ∃ (b c : Q →ₗ[ℂ] ℂ) (l : Form ℂ),
    ∀ X Y, H X Y = b Y • X + c X • Y + l X Y • (1 : Q) := by
  obtain ⟨b, b1, b2⟩ := h.getFirst
  obtain ⟨c, c1, c2⟩ := h.flip.getFirst
  simp only [LinearMap.flip_apply] at c1 c2
  let R := removePaths H b c
  have hR : PlaneTests R := h.remove b c
  have ho (i j : Fin 3) (hij : i ≠ j) (t : Fin 3) :
      coord t (R (axis i) (axis j)) = 0 := by
    by_cases hti : t = i
    · subst t
      simp [R, b2 i j hij, hij]
    by_cases htj : t = j
    · subst t
      simp [R, c2 j i (Ne.symm hij), (Ne.symm hij)]
    exact (hR.axes hij).outside (by simp [hti]) (by simp [htj])
  have z (t : Fin 3) : liftForm (coord t) R = 0 := by
    apply axis_ext
    · apply axis_ext
      · exact (hR.first _ probe_one).outside (coord_one t) (coord_one t)
      · intro j
        by_cases htj : t = j
        · subst t
          simp [R, c1 j]
        exact (hR.second _ (probe_axis j)).outside (coord_one t) (by simp [htj])
    · intro i
      apply axis_ext
      · by_cases hti : t = i
        · subst t
          simp [R, b1 i]
        exact (hR.first _ (probe_axis i)).outside (by simp [hti]) (coord_one t)
      · intro j
        by_cases hij : i = j
        · subst j
          exact hR.diag_zero ho i t
        exact ho i j hij t
  refine ⟨b, c, liftForm scalar R, ?_⟩
  intro X Y
  have hs : R X Y = scalar (R X Y) • (1 : Q) := by
    apply eq_scalar
    intro t
    change liftForm (coord t) R X Y = 0
    rw [z]
    rfl
  rw [liftForm_apply, ← hs, show R X Y = H X Y - b Y • X - c X • Y from rfl]
  simp only [← sub_add_eq_sub_sub, add_sub_cancel]

end PlaneTests
end QuantumSwitch.Paper.Exact
