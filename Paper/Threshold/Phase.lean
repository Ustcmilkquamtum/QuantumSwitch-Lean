import Paper.Threshold.Control

/-! # Complete control dephasing is the equal mixture of the identity and Pauli Z -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Threshold

def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

def pauliZ (T : Type) [Fintype T] [DecidableEq T] : ReferenceIsometry (Fin 2 × T) (Fin 2 × T) where
  matrix := diagonal (fun i => sign i.1)
  isometry := by
    rw [Matrix.diagonal_conjTranspose,diagonal_mul_diagonal]
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : (i,x) = (j,y)
    · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      fin_cases i <;> simp [sign]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

variable {T : Type} [Fintype T] [DecidableEq T]

theorem phase_entry (X : CMatrix (Fin 2 × T)) (a b : Fin 2) (x y : T) :
    (Channel.ofReferenceIsometry (pauliZ T)).map X (a,x) (b,y) =
      sign a * X (a,x) (b,y) * star (sign b) := by
  rw [Channel.ofReferenceIsometry_map,MatrixMap.ofReferenceIsometry_apply]
  simp [pauliZ,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem dephase_mixture (A : Channel (Fin 2 × T) (Fin 2 × T)) :
    Mixture (1/2) ((Wires.dephase Prod.fst).comp A) A
      ((Channel.ofReferenceIsometry (pauliZ T)).comp A) := by
  intro X
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Wires.comp_map,Wires.comp_map,Wires.dephase_entry,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,phase_entry]
  fin_cases i <;> fin_cases j <;> norm_num [sign] <;> ring

theorem threshold (A : Channel (Fin 2 × T) (Fin 2 × T)) :
    CompleteBound ((Wires.dephase Prod.fst).comp A) A (1/2) := by
  simpa only [show (1:ℝ) - 1/2 = 1/2 by norm_num] using (dephase_mixture A).complete (by norm_num)

end QuantumSwitch.Paper.Threshold
