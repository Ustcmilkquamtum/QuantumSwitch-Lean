import Accuracy.Lower.Encoded.Program.Control
import Accuracy.Lower.Encoded.Program.Filtered

/-!
# Bilinearity in the two program words
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    {k : ℕ} (τ : Probability)

theorem success_sum (u : I → ℂ) (v : J → ℂ)
    (A : I → CMatrix (Fin k)) (B : J → CMatrix (Fin k)) :
    success τ (∑ i, u i • A i) (∑ j, v j • B j) =
      ∑ i, ∑ j, (u i * v j) • success τ (A i) (B j) := by
  have hs : switchOp (∑ i, u i • A i) (∑ j, v j • B j) =
      ∑ i, ∑ j, (u i * v j) • switchOp (A i) (B j) := by
    change switchOpLeft _ (∑ i, u i • A i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change u i • switchOpRight (A i) (∑ j, v j • B j) = _
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_smul]
    rfl
  ext x y
  simp only [success,hs,dress_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_left_comm]

theorem success_scale (u v : ℂ) (A B : CMatrix (Fin k)) :
    success τ (u • A) (v • B) = (u*v) • success τ A B := by
  simpa only [Fintype.sum_unique] using
    success_sum τ (fun _ : Unit => u) (fun _ : Unit => v) (fun _ => A) (fun _ => B)

omit [DecidableEq H] in
theorem insert_column {T : Type} [Fintype T] [DecidableEq T]
    (A : Matrix T (T × H) ℂ) (u : H → ℂ) :
    A * ProgrammedSwitch.insert T u = ∑ h, u h • entry A h := by
  ext x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,ProgrammedSwitch.insert,
    Matrix.sum_apply,entry,mul_comm]

omit [Fintype I] [DecidableEq H] in
theorem controlled_insert (A : I → Matrix (Fin k) (Fin k × H) ℂ) (p : I × I)
    (u v : H → ℂ) :
    controlled A τ p * ProgrammedSwitch.insert (View k) (fun w => u w.1 * v w.2) =
      success τ (A p.1 * ProgrammedSwitch.insert (Fin k) u)
        (A p.2 * ProgrammedSwitch.insert (Fin k) v) := by
  rw [insert_column (A p.1),insert_column (A p.2),success_sum]
  ext x y
  simp [Matrix.mul_apply,Fintype.sum_prod_type,ProgrammedSwitch.insert,controlled,
    Matrix.sum_apply,mul_comm]

omit [Fintype I] [DecidableEq H] in
theorem controlled_filter (A : I → Matrix (Fin k) (Fin k × H) ℂ) (P : CMatrix H) :
    filtered (controlled A τ) (P ⊗ₖ P) = controlled (filtered A P) τ := by
  have he (i : I) (w : H) :
      entry (filtered A P i) w = A i * ProgrammedSwitch.insert (Fin k) (P.col w) := by
    ext x y
    simp [entry,filtered,Matrix.mul_apply,Fintype.sum_prod_type,
      ProgrammedSwitch.insert,Matrix.one_apply]
  funext p
  ext x ⟨y,w,v⟩
  change _ = success τ (entry (filtered A P p.1) w) (entry (filtered A P p.2) v) x y
  rw [he,he,← controlled_insert]
  simp [filtered,Matrix.mul_apply,Fintype.sum_prod_type,ProgrammedSwitch.insert,
    Matrix.one_apply]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
