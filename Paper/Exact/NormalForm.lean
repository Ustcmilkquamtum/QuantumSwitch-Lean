import Paper.Exact.Plane

/-!
# Fixed physical vectors (Lemma S2.3)

An amplitude is a bilinear map from the two input matrices to the
control-target matrix. This is equivalent to the coefficient tensor,
whose entries are the evaluations on pairs of matrix units.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open scoped Matrix

/-- Control blocks in output-input order. -/
def block (f p : Bit) : P →ₗ[ℂ] Q where
  toFun G := G.submatrix (Prod.mk f) (Prod.mk p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem block_apply (f p : Bit) (G : P) (u t : Bit) :
    block f p G u t = G (f, u) (p, t) := rfl

def diagOp (X Y : Q) : P :=
  Matrix.of fun u t => if u.1 = t.1 then (if u.1 = 0 then X else Y) u.2 t.2 else 0

@[simp] theorem block_zero (X Y : Q) : block 0 0 (diagOp X Y) = X := rfl
@[simp] theorem block_one (X Y : Q) : block 1 1 (diagOp X Y) = Y := rfl

@[simp] theorem block_ne (X Y : Q) {f p : Bit} (h : f ≠ p) :
    block f p (diagOp X Y) = 0 := by
  ext u t
  simp [diagOp, h]

def common : Q →ₗ[ℂ] P where
  toFun X := diagOp X X
  map_add' A B := by
    ext ⟨f,u⟩ ⟨p,t⟩
    by_cases h : f = p <;> simp [diagOp, h]
  map_smul' z A := by
    ext ⟨f,u⟩ ⟨p,t⟩
    by_cases h : f = p <;> simp [diagOp, h]

@[simp] theorem common_block (p : Bit) (X : Q) : block p p (common X) = X := by
  fin_cases p <;> rfl

@[simp] theorem common_ne (X : Q) {f p : Bit} (h : f ≠ p) :
    block f p (common X) = 0 := block_ne X X h

def switched (X Y : Q) : P := diagOp (Y * X) (X * Y)

@[simp] theorem switched_zero (X Y : Q) : block 0 0 (switched X Y) = Y * X := rfl
@[simp] theorem switched_one (X Y : Q) : block 1 1 (switched X Y) = X * Y := rfl

@[simp] theorem switched_ne (X Y : Q) {f p : Bit} (h : f ≠ p) :
    block f p (switched X Y) = 0 := block_ne _ _ h

theorem switched_scale (X Y : Q) (z w : ℂ) :
    switched (z • X) (w • Y) = (z * w) • switched X Y := by
  ext ⟨f,u⟩ ⟨p,t⟩
  by_cases h : f = p
  · subst p
    by_cases hf : f = 0 <;> simp [switched, diagOp, hf, smul_smul, mul_comm]
  · simp [switched, diagOp, h]

def difference : P →ₗ[ℂ] Q := block 1 1 - block 0 0

@[simp] theorem difference_switched (X Y : Q) :
    difference (switched X Y) = bracket X Y := rfl

@[simp] theorem difference_common (X : Q) : difference (common X) = 0 := sub_self _

/-- A pointwise support condition on unitary pairs only. The four
coefficients are initially permitted to depend on both inputs. -/
def Supported (G : Form P) : Prop :=
  ∀ U V : Q, Uᴴ * U = 1 → Vᴴ * V = 1 →
    ∃ e b c l : ℂ, G U V = e • switched U V + common (b • U + c • V + l • (1 : Q))

/-- The fixed coefficient data, containing 1 + 4 + 4 + 16 complex coordinates. -/
structure Coeff where
  e : ℂ
  b : Q →ₗ[ℂ] ℂ
  c : Q →ₗ[ℂ] ℂ
  l : Form ℂ

def Coeff.represents (n : Coeff) (G : Form P) : Prop :=
  ∀ X Y, G X Y = n.e • switched X Y +
    common (n.b Y • X + n.c X • Y + n.l X Y • (1 : Q))

def backward : Form Q :=
  LinearMap.mk₂ ℂ (fun X Y : Q => Y * X) (by intros; rw [mul_add])
    (by intros; rw [mul_smul_comm]) (by intros; rw [add_mul])
    (by intros; rw [smul_mul_assoc])

def rest (G : Form P) (e : ℂ) := liftForm (block 0 0) G - e • backward

@[simp] theorem rest_apply (G : Form P) (e : ℂ) (X Y : Q) :
    rest G e X Y = block 0 0 (G X Y) - e • (Y * X) := rfl

namespace Supported

variable {G : Form P} (h : Supported G)
include h

theorem probes {X Y : Q} (hX : Probe X) (hY : Probe Y) :
    ∃ e b c l : ℂ, G X Y = e • switched X Y + common (b • X + c • Y + l • (1 : Q)) := by
  obtain ⟨z, U, hU, rfl⟩ := hX
  obtain ⟨w, V, hV, rfl⟩ := hY
  obtain ⟨e, b, c, l, he⟩ := h U V hU hV
  refine ⟨e, w * b, z * c, z * w * l, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, he, switched_scale, smul_add, map_add, smul_smul]
  simp only [mul_comm, mul_left_comm]

theorem bracket_property : PointwiseBracket (liftForm difference G) := by
  intro X Y hX hY
  obtain ⟨e, b, c, l, he⟩ := h.probes hX hY
  exact ⟨e, by simp [he]⟩

theorem off {f p : Bit} (hfp : f ≠ p) (X Y : Q) : block f p (G X Y) = 0 := by
  have hz (A B : Q) (hA : Probe A) (hB : Probe B) : block f p (G A B) = 0 := by
    obtain ⟨e, b, c, l, he⟩ := h.probes hA hB
    simp [he, hfp]
  have all : liftForm (block f p) G = 0 := by
    apply axis_ext
    · apply axis_ext
      · exact hz _ _ probe_one probe_one
      · intro j; exact hz _ _ probe_one (probe_axis j)
    · intro i
      apply axis_ext
      · exact hz _ _ (probe_axis i) probe_one
      · intro j; exact hz _ _ (probe_axis i) (probe_axis j)
  change liftForm (block f p) G X Y = 0
  rw [all]
  rfl

theorem plane {e : ℂ} (he : ∀ X Y, difference (G X Y) = e • bracket X Y) :
    PlaneTests (rest G e) where
  first X hX := by
    obtain ⟨a, b, c, l, ha⟩ := h.probes hX probe_one
    refine ⟨a + b - e, 0, ?_⟩
    intro t
    simp [ha]
    ring
  second Y hY := by
    obtain ⟨a, b, c, l, ha⟩ := h.probes probe_one hY
    refine ⟨0, a + c - e, ?_⟩
    intro t
    simp [ha]
    ring
  diag i := by
    obtain ⟨a, b, c, l, ha⟩ := h.probes (probe_axis i) (probe_axis i)
    refine ⟨b, c, ?_⟩
    intro t
    simp [ha, axis_sq]
  pairs X Y hX hY hne := by
    obtain ⟨a, b, c, l, ha⟩ := h.probes hX hY
    have ea := he X Y
    rw [ha, map_add, map_smul, difference_switched, difference_common, add_zero] at ea
    have hae : a = e := smul_left_injective ℂ hne ea
    subst a
    refine ⟨b, c, ?_⟩
    intro t
    simp [ha]

theorem exists_coeff : ∃ n : Coeff, n.represents G := by
  obtain ⟨e, he⟩ := h.bracket_property.constant
  obtain ⟨b, c, l, hr⟩ := (h.plane he).normal
  refine ⟨⟨e,b,c,l⟩, ?_⟩
  intro X Y
  change G X Y = e • switched X Y + common (b Y • X + c X • Y + l X Y • (1 : Q))
  rw [← hr]
  have hdiff : block 1 1 (G X Y) - block 0 0 (G X Y) = e • (X * Y - Y * X) := he X Y
  rw [smul_sub] at hdiff
  suffices hblocks : ∀ f p : Bit, block f p (G X Y) =
      block f p (e • switched X Y + common (rest G e X Y)) by
    ext ⟨f,u⟩ ⟨p,t⟩
    exact congrArg (fun T : Q => T u t) (hblocks f p)
  intro f p
  by_cases hfp : f = p
  · subst f
    fin_cases p
    · simp
    · change block 1 1 (G X Y) = block 1 1 (e • switched X Y + common (rest G e X Y))
      simp only [map_add, map_smul, switched_one, common_block, rest_apply]
      calc
        _ = e • (X * Y) - e • (Y * X) + block 0 0 (G X Y) := sub_eq_iff_eq_add.mp hdiff
        _ = _ := by rw [sub_add_eq_add_sub, add_sub_assoc]
  · simp [h.off hfp, hfp]

end Supported

theorem Coeff.represents.diff {G : Form P} {n : Coeff} (h : n.represents G) (X Y : Q) :
    difference (G X Y) = n.e • bracket X Y := by simp [h X Y]

theorem Coeff.represents.rest_eq {G : Form P} {n : Coeff} (h : n.represents G) (X Y : Q) :
    rest G n.e X Y = n.b Y • X + n.c X • Y + n.l X Y • (1 : Q) := by
  simp [h X Y]

theorem Coeff.represents.unique {G : Form P} {n m : Coeff}
    (hn : n.represents G) (hm : m.represents G) : n = m := by
  have he : n.e = m.e := smul_left_injective ℂ (bracket_axis_ne (by decide : (0 : Fin 3) ≠ 1))
    ((hn.diff (axis 0) (axis 1)).symm.trans (hm.diff (axis 0) (axis 1)))
  have hrest (X Y : Q) :
      n.b Y • X + n.c X • Y + n.l X Y • (1 : Q) =
      m.b Y • X + m.c X • Y + m.l X Y • (1 : Q) := by
    rw [← hn.rest_eq, ← hm.rest_eq, he]
  have hb : n.b = m.b := by
    apply axis_ext
    · simpa using congrArg (coord 0) (hrest (axis 0) 1)
    · intro j
      obtain ⟨i, hij⟩ : ∃ i, i ≠ j := by fin_cases j <;> decide
      simpa [hij] using congrArg (coord i) (hrest (axis i) (axis j))
  have hc : n.c = m.c := by
    apply axis_ext
    · simpa using congrArg (coord 0) (hrest 1 (axis 0))
    · intro i
      obtain ⟨j, hji⟩ : ∃ j, j ≠ i := by fin_cases i <;> decide
      simpa [hji] using congrArg (coord j) (hrest (axis i) (axis j))
  have hl : n.l = m.l := by
    apply LinearMap.ext; intro X
    apply LinearMap.ext; intro Y
    simpa [hb, hc] using congrArg scalar (hrest X Y)
  cases n; cases m
  simp only at he hb hc hl
  congr

/-- Supplement S2.3, Eq. (normal-form), including uniqueness. -/
theorem physical_normal_form (G : Form P) (h : Supported G) :
    ∃! n : Coeff, n.represents G := by
  obtain ⟨n, hn⟩ := h.exists_coeff
  exact ⟨n, hn, fun _ h' => h'.unique hn⟩

end QuantumSwitch.Paper.Exact
