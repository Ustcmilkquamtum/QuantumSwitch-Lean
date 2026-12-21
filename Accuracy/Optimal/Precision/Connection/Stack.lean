import Accuracy.Optimal.Precision.Connection.Measure

/-! # The single-site stack is a contraction in the source group -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World Film
namespace Connection

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q)

def recover (j : Fin k) : CMatrix (S.Evidence C a) :=
  S.piece C a true s e e 1 (columnUnit (0,j)) 1

theorem diagonal (i j : Fin k) :
    (recover S C a e s i)ᴴ * recover S C a e s j = S.grpLine C a true s e 1 i j := by
  simp only [recover,Setting.piece_adj,Setting.piece_mul,Matrix.conjTranspose_one,
    Matrix.one_mul,col_adj,col_mul,ite_true,Setting.grpLine,ite_eq_right (show (1:Bit) ≠ 0 by decide)]

theorem contraction : Bound 1 (stack (recover S C a e s)) := by
  intro v
  rw [weight_form,stack_gram,one_mul]
  simp only [diagonal,Setting.grpLine,ite_eq_right (show (1:Bit) ≠ 0 by decide),Setting.sumY]
  apply testReal_bound
  · simp only [Setting.piece_adj,Matrix.conjTranspose_one]
  · simp only [Setting.piece_mul,Matrix.one_mul]

variable (p : Trial K)

def sliceWave := (S.packet C a p).sliced c e S.G S.O (stack (recover S C a e s))

theorem slice_charge (w : World k K) :
    testPair (S.grpLine C a true s e 1)
      (fun m => (S.packet C a p).links c e S.G S.O m w) =
      weight (sliceWave S C a c e s p w) :=
  read_pair _ _ _ _ _ _ _ (diagonal S C a e s)

theorem price_at (v : Pair k → S.Evidence C a → ℂ) :
    (∑ l, weight ((k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ v m)) =
      ‖fee K S.B‖^2/k * testPair (S.grpLine C a true s e 1) v := by
  let M := fun l m => S.transfer C a s c e l m 1
  let D := S.grpLine C a true s e 1
  have ht := price_diagonal M D (S.transfer_YY_total C a c e s) v
  have he := weighted_rows (k:ℂ)⁻¹ (fee K S.B) M v
  rw [ht,norm_inv,Complex.norm_natCast] at he
  simp only [Setting.atomA,Setting.transfer_full]
  rw [he]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp
  rfl


end Connection

end QuantumSwitch.Accuracy.Optimal.Precision
