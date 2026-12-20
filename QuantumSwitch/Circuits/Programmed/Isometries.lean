import QuantumSwitch.Channels.Wires

/-!
# A fixed workspace for a programmed channel in two orders

The memory before the unconditional call is the direct sum I ⊕ H. Its
left summand stores a residual index of the known processor, and its right
summand stores the unconsumed program. These orthogonal subspaces encode
the control coherently. The second isometry restores the control and
uses the very same environment I in the two branches.
-/

namespace QuantumSwitch.ProgrammedSwitch

open QIT Matrix Wires

noncomputable section

variable {T H I : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
  (D : ReferenceIsometry (T × H) (T × I))

def early : Matrix (T × (I ⊕ H)) ((Fin 2 × T) × H) ℂ :=
  Matrix.of fun r p => match r.2 with
    | .inl i => if p.1.1 = 0 then D.matrix (r.1,i) (p.1.2,p.2) else 0
    | .inr h => if p.1.1 = 1 ∧ r.1 = p.1.2 ∧ h = p.2 then 1 else 0

def late : Matrix ((Fin 2 × T) × I) (T × (I ⊕ H)) ℂ :=
  Matrix.of fun p r => match r.2 with
    | .inl i => if p.1.1 = 0 ∧ p.1.2 = r.1 ∧ p.2 = i then 1 else 0
    | .inr h => if p.1.1 = 1 then D.matrix (p.1.2,p.2) (r.1,h) else 0

private theorem gram (x y : T) (g h : H) :
    (∑ z, ∑ i, star (D.matrix (z,i) (x,g)) * D.matrix (z,i) (y,h)) =
      if x = y then if g = h then 1 else 0 else 0 := by
  have he := congrArg (fun Z => Z (x,g) (y,h)) D.isometry
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq, ite_and] using he

theorem early_isometry : (early D)ᴴ * early D = 1 := by
  ext ⟨⟨c,x⟩,g⟩ ⟨⟨b,y⟩,h⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases c <;> fin_cases b <;>
    simp [Fintype.sum_sum_type, Matrix.conjTranspose_apply, early, Matrix.one_apply,
      ite_and, Finset.sum_ite_irrel]
  · exact gram D _ _ _ _
  · simp [eq_comm, apply_ite (starRingEnd ℂ)]

theorem late_isometry : (late D)ᴴ * late D = 1 := by
  ext ⟨x,g⟩ ⟨y,h⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  cases g <;> cases h <;>
    simp [Matrix.conjTranspose_apply, late, Matrix.one_apply, ite_and, Finset.sum_ite_irrel]
  · simp [eq_comm, apply_ite (starRingEnd ℂ)]
  · exact gram D _ _ _ _

def before : ReferenceIsometry ((Fin 2 × T) × H) (T × (I ⊕ H)) where
  matrix := early D
  isometry := early_isometry D

def after : ReferenceIsometry (T × (I ⊕ H)) ((Fin 2 × T) × I) where
  matrix := late D
  isometry := late_isometry D

end

end QuantumSwitch.ProgrammedSwitch
