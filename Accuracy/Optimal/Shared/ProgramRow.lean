import Accuracy.Optimal.Shared.ProgramSymbol
import Accuracy.Optimal.Moments.Expansion

/-! # The measured row is the right derivative of the physical polynomial -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Lower.Frame Moments Moments.Layers

variable {k : ℕ} [NeZero k]

def derivativeRow (c e : Bit) (A B : CMatrix (Fin k))
    (f : Basis k → Fin k → ℂ) (V : Basis k) : Fin k → ℂ :=
  A *ᵥ fun x => ∑ y, Haar.D (c,x) (e,y) (fun U => (B *ᵥ f U) y) V

variable {L : Layers} (a : L.Rows (Data k)) (M : Matrix (L.Space (Data k)) (Fin k) ℂ)

theorem marked_sample (c e : Bit) (A B : CMatrix (Fin k)) (V : Basis k) :
    onFrame a (L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) M) V =
      derivativeRow c e A B (onFrame a M) V := by
  funext i
  have hf (x y : Fin k) :
      Haar.D (c,x) (e,y) (fun U => (B *ᵥ onFrame a M U) y) V =
        sample a (L.gen (Matrix.single (c,x) (e,y) 1) * (M * Bᵀ)) V.val y := by
    have he : (fun U => (B *ᵥ onFrame a M U) y) =
        fun U => onFrame a (M * Bᵀ) U y := by
      funext U
      rw [onFrame,onFrame,sample_output]
    rw [he,onFrame_deriv]
    rfl
  rw [derivativeRow,mulVec,dotProduct,onFrame,markedSum,sample,Matrix.mul_sum,
    Matrix.sum_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hf]
  change sample a (L.gen (Matrix.single (c,x) (e,y) 1) *
    (M * (A * Matrix.single x y 1 * B)ᵀ)) V.val i = _
  rw [transpose_mul,← Matrix.mul_assoc M,← Matrix.mul_assoc _ (M * Bᵀ),
    sample_output,← mulVec_mulVec,Matrix.single_mulVec_eq,one_mul,
    mulVec_smul,Pi.smul_apply,mulVec_single_one,Matrix.col_apply,smul_eq_mul,mul_comm]

theorem marked_embed (c e : Bit) (A B : CMatrix (Fin k)) :
    embed a * L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) M =
      L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) (embed a * M) := by
  rw [markedSum,markedSum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,(embed_gen a _).eq,Matrix.mul_assoc,← Matrix.mul_assoc (embed a)]

theorem marked_mass (c e : Bit) (A B : CMatrix (Fin k)) :
    hsMass (L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) (embed a * M)) =
      ∫ V, weight (derivativeRow c e A B (onFrame a M) V) ∂unitaryHaarMeasure := by
  rw [← marked_embed]
  have h := pack_weight a (L.markedSum (rowLeft c) (rowRight e) (rowFilter A B) M)
  simp_rw [marked_sample] at h
  rw [hsMass_vec]
  exact h

variable {X : Type} [Fintype X]

theorem sample_mass (M : Matrix (L.Space (Data k)) X ℂ) :
    hsMass (embed a * M) = ∫ V, weight (onFrame a M V) ∂unitaryHaarMeasure := by
  rw [hsMass_vec]
  exact pack_weight a M

theorem tilted_sample_mass (M : Matrix (L.Space (Data k)) X ℂ) (P : CMatrix (Data k)) :
    hsMass (L.action P * (embed a * M)) =
      ∫ V : Basis k, weight (sample a M (V.val * P)) ∂unitaryHaarMeasure := by
  simp_rw [sample_mul]
  rw [← Matrix.mul_assoc,← (embed_action a P).eq,Matrix.mul_assoc,sample_mass]
  rfl

end QuantumSwitch.Accuracy.Optimal.Shared
