import Accuracy.Lower.Encoded.TapStep
import QuantumSwitch.Channels.Code

/-!
# Coherent erasure and the observed binary instrument

The inverse isometry is completed on the orthogonal complement by a
fixed reset. This makes the instrument deterministic on all inputs,
including states that cannot be produced by the promised oracle.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap

open Matrix QIT
open scoped ComplexConjugate

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def select (b : Bool) : Matrix X (Bool × X) ℂ :=
  Matrix.of fun x y => if (b,x) = y then 1 else 0

def project (b : Bool) : MatrixMap (Bool × X) X :=
  MatrixMap.ofKraus (fun _ : Unit => select b)

theorem project_apply (b : Bool) (ρ : CMatrix (Bool × X)) (i j : X) :
    project b ρ i j = ρ (b,i) (b,j) := by
  simp [project,MatrixMap.ofKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,
    select,ite_mul,mul_ite,← starRingEnd_apply]

theorem project_total (ρ : CMatrix (Bool × X)) :
    ∑ b, (project b ρ).trace = ρ.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,project_apply]
  rw [Fintype.sum_prod_type]

def measurement (V : ReferenceIsometry (Bool × X) Y) (x : X) :
    Instrument (.of Y) (fun _ : Bool => .of X) where
  op b := (project b).comp (QuantumSwitch.Code.decode V (QIT.Classical.basisState (false,x))).map
  cp b := MatrixMap.isCompletelyPositive_comp _ _ (MatrixMap.ofKraus_completelyPositive _)
    (Channel.completelyPositive _)
  total ρ := by
    simp only [LinearMap.comp_apply]
    rw [project_total]
    exact Channel.tracePreserving _ _

theorem project_mark (a b : Bool) (M ρ : CMatrix X) :
    project a (marked b M * ρ * (marked b M)ᴴ) =
      if a = b then M * ρ * Mᴴ else 0 := by
  ext i j
  rw [project_apply]
  by_cases h : a = b <;>
    simp [h,Matrix.mul_apply,Matrix.conjTranspose_apply,marked]

theorem measurement_mark (V : ReferenceIsometry (Bool × X) Y) (x : X)
    (a b : Bool) (M ρ : CMatrix X) :
    (measurement V x).op a ((V.matrix * marked b M) * ρ * (V.matrix * marked b M)ᴴ) =
      if a = b then M * ρ * Mᴴ else 0 := by
  have hx : (V.matrix * marked b M) * ρ * (V.matrix * marked b M)ᴴ =
      (QuantumSwitch.Code.encode V).map (marked b M * ρ * (marked b M)ᴴ) := by
    simp only [QuantumSwitch.Code.encode_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hx,measurement,LinearMap.comp_apply,QuantumSwitch.Code.decode_encode,project_mark]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap
