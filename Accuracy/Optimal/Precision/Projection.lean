import Accuracy.Optimal.Precision.Types

/-!
# Two-sided X restriction on a released A test

The support depends on the group and on the auxiliary label.
The source and target projections need not coincide. In particular
no commutation of a transfer with the support projection is used.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker

/-- Direct sum over the two coherent groups. -/
def groups (A : Bit → CMatrix (Pair k)) : CMatrix (Record k) :=
  Matrix.of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

/-- A transfer in either orientation. -/
def move (c d : Bit) (D : CMatrix (Pair k)) : CMatrix (Record k) :=
  Matrix.of fun i j => if i.1 = c ∧ j.1 = d then D i.2 j.2 else 0

theorem groups_mul (A B : Bit → CMatrix (Pair k)) :
    groups A * groups B = groups (fun c => A c * B c) := by
  ext ⟨c,r⟩ ⟨d,s⟩
  by_cases h : c = d <;>
    simp [groups, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, h]

theorem groups_adjoint (A : Bit → CMatrix (Pair k)) :
    (groups A)ᴴ = groups (fun c => (A c)ᴴ) := by
  ext ⟨c,r⟩ ⟨d,s⟩
  by_cases h : c = d <;> simp [groups, h, eq_comm]

theorem groups_move (A : Bit → CMatrix (Pair k)) (c d : Bit) (D : CMatrix (Pair k)) :
    groups A * move c d D = move c d (A c * D) := by
  ext ⟨a,r⟩ ⟨b,s⟩
  by_cases h : a = c <;> by_cases h' : b = d <;>
    simp [groups, move, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, h, h']

theorem move_groups (A : Bit → CMatrix (Pair k)) (c d : Bit) (D : CMatrix (Pair k)) :
    move c d D * groups A = move c d (D * A d) := by
  ext ⟨a,r⟩ ⟨b,s⟩
  by_cases h : a = c <;> by_cases h' : b = d <;>
    simp [groups, move, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, h, h']

theorem move_adjoint (c d : Bit) (D : CMatrix (Pair k)) :
    (move c d D)ᴴ = move d c Dᴴ := by
  ext ⟨a,r⟩ ⟨b,s⟩
  simp [move, and_comm, apply_ite (starRingEnd ℂ)]

def projX (P : Bit → CMatrix (Fin k)) : CMatrix (Record k) :=
  groups (fun c => P c ⊗ₖ (1 : CMatrix (Fin k)))

theorem projX_idempotent {P : Bit → CMatrix (Fin k)} (h : ∀ c, P c * P c = P c) :
    projX P * projX P = projX P := by
  simp only [projX, groups_mul, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one]

theorem projX_hermitian {P : Bit → CMatrix (Fin k)} (h : ∀ c, (P c)ᴴ = P c) :
    (projX P)ᴴ = projX P := by
  simp only [projX, groups_adjoint, Matrix.conjTranspose_kronecker, h,
    Matrix.conjTranspose_one]

/-- On the projected-output action the block is compressed on both sides. -/
theorem compressed_move (P : Bit → CMatrix (Fin k)) (c d : Bit)
    (X Y : CMatrix (Fin k)) :
    projX P * move c d (X ⊗ₖ Y) * projX P =
      move c d ((P c * X * P d) ⊗ₖ Y) := by
  simp only [projX, groups_move, move_groups, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem projected_action (P : Bit → CMatrix (Fin k)) (c d : Bit) (X Y : CMatrix (Fin k))
    {u : Record k → ℂ} (hu : projX P *ᵥ u = u) :
    projX P *ᵥ (move c d (X ⊗ₖ Y) *ᵥ u) =
      move c d ((P c * X * P d) ⊗ₖ Y) *ᵥ u := by
  rw [← compressed_move, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec]

/-- One primary A-test branch, prior to helper processing. The scalar
is the amplitude d₁/√3 and is left explicit to track the reciprocal. -/
def testA (G : Geometry k) (C : Fin K → CMatrix (Pair k)) (a : Tag K) (δ : ℂ) :
    CMatrix (Record k) := δ • (groups (fun c => C (angle a c)) * G.R)

theorem testA_range (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (P : Fin K → CMatrix (Fin k)) (a : Tag K) (δ : ℂ)
    (h : ∀ t, (P t ⊗ₖ (1 : CMatrix (Fin k))) * C t = C t) :
    projX (fun c => P (angle a c)) * testA G C a δ = testA G C a δ := by
  rw [testA, Matrix.mul_smul, ← Matrix.mul_assoc, projX, groups_mul]
  simp only [h]

theorem testA_support (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (P : Fin K → CMatrix (Fin k)) (a : Tag K) (δ : ℂ)
    (h : ∀ t, (P t ⊗ₖ (1 : CMatrix (Fin k))) * C t = C t) (v : Record k → ℂ) :
    projX (fun c => P (angle a c)) *ᵥ (testA G C a δ *ᵥ v) = testA G C a δ *ᵥ v := by
  rw [Matrix.mulVec_mulVec, testA_range G C P a δ h]

theorem testA_pair (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (a : Tag K) (δ : ℂ) (c d : Bit) (D : CMatrix (Pair k)) :
    (testA G C a δ)ᴴ * move c d D * testA G C a δ =
      (conj δ * δ) • (G.Rᴴ * move c d
        ((C (angle a c))ᴴ * D * C (angle a d)) * G.R) := by
  simp only [testA, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, groups_adjoint,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.mul_assoc G.Rᴴ, groups_move, ← Matrix.mul_assoc _ _ G.R,
    Matrix.mul_assoc G.Rᴴ, move_groups]
  rw [mul_comm δ]
  rfl

end QuantumSwitch.Accuracy.Optimal.Precision
