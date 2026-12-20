import QuantumSwitch.Circuits.Programmed.Isometries
import QuantumSwitch.Circuits.Programmed.Mixed
import QuantumSwitch.Channels.Switch

/-!
# The two orders at the level of amplitudes

Fixing the Kraus index of the unconditional call and the final processor
record gives the required diagonal matrix on control and target. The
calculation precedes the trace over any of these indices.
-/

namespace QuantumSwitch.ProgrammedSwitch

open QIT Matrix Wires

noncomputable section

variable {T H I : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
  (D : ReferenceIsometry (T × H) (T × I)) (B : CMatrix T) (i : I)

def raw : Matrix (Fin 2 × T) ((Fin 2 × T) × H) ℂ :=
  slice (late D) i * (keep (I ⊕ H) B * early D)

theorem raw_apply (c b : Fin 2) (y x : T) (h : H) :
    raw D B i (c,y) ((b,x),h) =
      if c = b then
        if c = 0 then ∑ z, B y z * D.matrix (z,i) (x,h)
        else ∑ z, D.matrix (y,i) (z,h) * B z x
      else 0 := by
  rw [raw, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [keep_mul_apply]
  fin_cases c <;> fin_cases b <;>
    simp [Fintype.sum_sum_type, late, early, ite_and, ite_mul, mul_ite, Finset.sum_ite_irrel]

omit [DecidableEq H] in
theorem insert_entry {A : Type} (K : Matrix A (T × H) ℂ) (v : H → ℂ) (a : A) (x : T) :
    (K * insert T v) a x = ∑ h, K a (x,h) * v h := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, insert, Finset.sum_ite_irrel]

theorem order (v : H → ℂ) :
    raw D B i * insert (Fin 2 × T) v =
      switchOp (slice D.matrix i * insert T v) B := by
  ext ⟨c,y⟩ ⟨b,x⟩
  rw [insert_entry, switchOp_apply]
  simp_rw [raw_apply]
  by_cases hcb : c = b
  · subst b
    by_cases hc : c = 0
    · simp only [ite_true, ite_eq_left hc]
      rw [Matrix.mul_apply]
      simp only [insert_entry, slice_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    · simp only [ite_true, ite_eq_right hc]
      rw [Matrix.mul_apply]
      simp only [insert_entry, slice_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp [hcb]

end

end QuantumSwitch.ProgrammedSwitch
