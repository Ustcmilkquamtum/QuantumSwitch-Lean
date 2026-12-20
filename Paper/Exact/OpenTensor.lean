import Paper.Exact.Causal

/-!
# The fixed vector on the eight labelled wires (Lemma S2.3)

Keep the past and future in matrix indices (f,u),(p,t) and leave the
four open slot indices explicit. This section supplies the two inverse
maps between the wire tensor and its bilinear contraction, and states
the uniqueness theorem directly for unfilled tensors.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

variable {V : Type} [AddCommMonoid V] [Module ℂ V]

/-- Tensor indices are input then output, so the matrix entries are
selected in the opposite order. This vector link is bilinear. -/
def slotLink (D : Bit → Bit → V) : Q →ₗ[ℂ] V where
  toFun X := ∑ j, ∑ i, X j i • D i j
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z X := by simp [smul_smul]

@[simp] theorem slotLink_E (D : Bit → Bit → V) (i j : Bit) :
    slotLink D (E j i) = D i j := by
  fin_cases i <;> fin_cases j <;> simp [slotLink]

def pairLink (D : Bit → Bit → Bit → Bit → V) : Form V :=
  slotLink (fun i j => slotLink (D i j))

@[simp] theorem pairLink_E (D : Bit → Bit → Bit → Bit → V) (i j k l : Bit) :
    pairLink D (E j i) (E l k) = D i j k l := by
  simp [pairLink]

abbrev OpenTensor := Bit → Bit → Bit → Bit → P

/-- Wire amplitude of a given tensor, evaluated at arbitrary input
operators. This is the contraction in (S2.C). -/
theorem pairLink_entry (D : OpenTensor) (X Y : Q) (p t f u : Bit) :
    pairLink D X Y (f,u) (p,t) =
      ∑ j, ∑ i, ∑ l, ∑ k, X j i * Y l k * D i j k l (f,u) (p,t) := by
  rw [recover_wire]
  simp only [wire, pairLink_E]

theorem pairLink_wire (G : Form P) :
    pairLink (fun i j k l => G (E j i) (E l k)) = G := by
  apply LinearMap.ext; intro X
  apply LinearMap.ext; intro Y
  ext ⟨f,u⟩ ⟨p,t⟩
  rw [pairLink_entry, recover_wire G]
  rfl

/-- The three free tensors on B, A, and both slots. -/
structure PhysicalTensors where
  e : ℂ
  b : Bit → Bit → ℂ
  c : Bit → Bit → ℂ
  l : Bit → Bit → Bit → Bit → ℂ

def Coeff.tensors (n : Coeff) : PhysicalTensors where
  e := n.e
  b k l := n.b (E l k)
  c i j := n.c (E j i)
  l i j k l := n.l (E j i) (E l k)

def PhysicalTensors.coeff (z : PhysicalTensors) : Coeff where
  e := z.e
  b := slotLink z.b
  c := slotLink z.c
  l := pairLink z.l

@[simp] theorem PhysicalTensors.tensors_coeff (z : PhysicalTensors) :
    z.coeff.tensors = z := by
  simp [coeff, Coeff.tensors]

/-- For fixed slot indices, multiplication of the two matrix units
contracts the intermediate identity wire. The two single-slot terms
retain the appropriate input and output identity wires. -/
def PhysicalTensors.vector (z : PhysicalTensors) : OpenTensor := fun i j k l =>
  z.e • switched (E j i) (E l k) +
    common (z.b k l • E j i + z.c i j • E l k + z.l i j k l • (1 : Q))

theorem Coeff.represents.vector {D : OpenTensor} {n : Coeff}
    (h : n.represents (pairLink D)) : n.tensors.vector = D := by
  funext i j k l
  exact ((h (E j i) (E l k)).symm.trans (pairLink_E D i j k l))

private theorem switched_add_left (X X' Y : Q) :
    switched (X + X') Y = switched X Y + switched X' Y := by
  ext ⟨f,u⟩ ⟨p,t⟩
  by_cases h : f = p
  · subst p
    by_cases hf : f = 0 <;> simp [switched, diagOp, hf, mul_add, add_mul]
  · simp [switched, diagOp, h]

private theorem switched_add_right (X Y Y' : Q) :
    switched X (Y + Y') = switched X Y + switched X Y' := by
  ext ⟨f,u⟩ ⟨p,t⟩
  by_cases h : f = p
  · subst p
    by_cases hf : f = 0 <;> simp [switched, diagOp, hf, mul_add, add_mul]
  · simp [switched, diagOp, h]

def Coeff.form (n : Coeff) : Form P :=
  LinearMap.mk₂ ℂ (fun X Y => n.e • switched X Y +
    common (n.b Y • X + n.c X • Y + n.l X Y • (1 : Q)))
    (by
      intro X X' Y
      simp only [switched_add_left, smul_add, map_add, add_smul, LinearMap.add_apply]
      abel)
    (by
      intro z X Y
      have hs : switched (z • X) Y = z • switched X Y := by
        simpa using switched_scale X Y z 1
      simp only [hs, map_smul, LinearMap.smul_apply, smul_add, map_add, smul_smul,
        smul_eq_mul, mul_comm])
    (by
      intro X Y Y'
      simp only [switched_add_right, smul_add, map_add, add_smul]
      abel)
    (by
      intro z X Y
      have hs : switched X (z • Y) = z • switched X Y := by
        simpa using switched_scale X Y 1 z
      simp only [hs, map_smul, smul_add, map_add, smul_smul, smul_eq_mul, mul_comm])

theorem PhysicalTensors.represents (z : PhysicalTensors) :
    z.coeff.represents (pairLink z.vector) := by
  have h : z.vector = fun i j k l => z.coeff.form (E j i) (E l k) := by
    funext i j k l
    change _ = z.e • switched (E j i) (E l k) + common
      (slotLink z.b (E l k) • E j i + slotLink z.c (E j i) • E l k +
        pairLink z.l (E j i) (E l k) • (1 : Q))
    simp [vector]
  rw [h, pairLink_wire]
  exact fun _ _ => rfl

/-- Lemma S2.3, in the unfilled tensor formulation. The premise involves
only the linked amplitudes of unitary pairs. -/
theorem physical_vector (D : OpenTensor) (h : Supported (pairLink D)) :
    ∃! z : PhysicalTensors, z.vector = D := by
  obtain ⟨n, hn, hu⟩ := physical_normal_form _ h
  refine ⟨n.tensors, hn.vector, ?_⟩
  intro z hz
  have he := z.represents
  rw [hz] at he
  exact z.tensors_coeff.symm.trans (congrArg Coeff.tensors (hu z.coeff he))

end QuantumSwitch.Paper.Exact
