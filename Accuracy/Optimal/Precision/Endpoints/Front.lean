import Accuracy.Optimal.Precision.Endpoints.Stream
import Accuracy.Optimal.Precision.SectorTail

/-! # Isolating the private memory and the two outer legs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

open Capture MarkArray PhysicalPlan

variable {D : Type} [DecidableEq D]

abbrev Batch (k q : ℕ) (D : Type) := Fin k × Hidden k (Tape k q × D)

def regroup (k q : ℕ) (D : Type) : Batch k q D ≃ EndSpace k q × D where
  toFun p := ((p.1,p.2.1.1,p.2.2),p.2.1.2)
  invFun p := (p.1.1,(p.1.2.1,p.2),p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_entry (X Z : CMatrix (Fin k)) (Y : CMatrix (Tape k q)) :
    X ⊗ₖ ((Y ⊗ₖ (1 : CMatrix D)) ⊗ₖ Z) =
      adjoin (regroup k q D) (X ⊗ₖ (Y ⊗ₖ Z)) := by
  ext ⟨i,⟨s,d⟩,j⟩ ⟨r,⟨t,f⟩,l⟩
  change X i r * (Y s t * (1 : CMatrix D) d f * Z j l) =
    X i r * (Y s t * Z j l) * (1 : CMatrix D) d f
  ring

theorem points (s : Fin q) (c e : Bit) :
    (∑ l : Pair k, ∑ m, point s c e l m) = transfer k s c e := by
  simp only [transfer,Fintype.sum_prod_type,atom]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K)

abbrev spectator := (S.campaign a).End × C.env

def factor (k : ℕ) (z : ℂ) := ((k:ℂ)⁻¹)^2 * z

theorem single_point (s : Fin q) (c e : Bit) (l m : Pair k) :
    columnUnit l ⊗ₖ ((S.paid C a c e).left s l m ⊗ₖ columnUnit m) =
      fee K S.B • adjoin (regroup k q (spectator S C a)) (point s c e l m) := by
  change columnUnit l ⊗ₖ ((atSite s (aUnit K S.B c e l m) ⊗ₖ
    (1 : CMatrix (spectator S C a))) ⊗ₖ columnUnit m) = _
  rw [strip_a,SiteOp.scalar,Matrix.smul_kronecker,Matrix.smul_kronecker,
    Matrix.kronecker_smul,split_entry]
  rfl

theorem single_all (c e : Bit) :
    MarkArray.endpoint (S.paid C a c e).single =
      factor k (fee K S.B) • adjoin (regroup k q (spectator S C a)) (stream k q c e) := by
  simp only [MarkArray.endpoint,Marks.single,Marks.one,Matrix.kronecker_smul,
    Iso.left_sum,single_point,← Finset.smul_sum,← map_sum]
  conv_lhs => rw [Finset.sum_comm]
  simp only [points,smul_smul,factor,sq,mul_assoc,stream]

theorem other_end (c e : Bit) :
    MarkArray.endpoint (S.paid C a c e).flip.single =
      factor k (star (fee K S.B)) • adjoin (regroup k q (spectator S C a)) (stream k q e c) := by
  rw [← Marks.single_dual,MarkArray.dual_endpoint,single_all,Matrix.conjTranspose_smul,
    adjoin.adjoint,stream_star]
  simp only [factor,star_mul',star_pow,star_inv₀,star_natCast]


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
