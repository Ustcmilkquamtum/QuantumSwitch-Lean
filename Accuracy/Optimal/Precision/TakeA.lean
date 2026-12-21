import Accuracy.Optimal.Precision.AunitAction
import Accuracy.Optimal.Precision.FieldA

/-! # Recovering a partial transfer from an actual mark array -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open Target

theorem takeOut_measure (J : Readout k (S.Rest C a)) (z : J.labels) (v : S.Evidence C a → ℂ) :
    S.observe C a J z *ᵥ v = J.apply z (S.takeOut C a v) := by
  funext x
  refine relabel_mul (Equiv.refl _) (S.dropTape C a).symm ?_ v x
  intro i j
  rfl

theorem takeOut_mark (c e : Bit) (s : Fin q) (l m : Pair k)
    (v : Film k K (S.Evidence C a)) (w : World k K) :
    S.takeOut C a (latent (((S.paid C a c e).left s l m) ⊗ₖ (1 : CMatrix (Fin k))) v w) =
      (atSite s (aUnit K S.B c e l m) ⊗ₖ (1 : CMatrix (S.Rest C a))) *ᵥ
        S.takeOut C a (v w) := by
  rw [latent_at]
  funext x
  change (((1 : CMatrix (WireOut k K)) ⊗ₖ
    (((S.paid C a c e).left s l m) ⊗ₖ (1 : CMatrix (Fin k)))) *ᵥ
      v w) ((S.dropTape C a).symm x) = _
  refine relabel_mul (S.dropTape C a).symm (S.dropTape C a).symm ?_ (v w) x
  intro i j
  rcases i with ⟨t,u,a₁,e₁,r⟩
  rcases j with ⟨p,w,a₂,e₂,d⟩
  let F := atSite s (aUnit K S.B c e l m)
  change (1 : CMatrix (WireOut k K)) u w *
      ((F t p * (1 : CMatrix ((S.campaign a).End × C.env)) (a₁,e₁) (a₂,e₂)) *
        (1 : CMatrix (Fin k)) r d) =
    F t p * (1 : CMatrix (WireOut k K × (S.campaign a).End × C.env × Fin k))
      (u,a₁,e₁,r) (w,a₂,e₂,d)
  simp only [Matrix.one_apply,Prod.mk.injEq,ite_and,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one]
  split_ifs <;> rfl

theorem takeOut_sum (c e : Bit) (I : Finset (Fin q)) (x : Fin k) (m : Pair k)
    (u : Fin k → ℂ) (v : Film k K (S.Evidence C a)) (w : World k K) :
    S.takeOut C a (∑ y, conj (u y) • ∑ s ∈ I,
      latent (((S.paid C a c e).left s (x,y) m) ⊗ₖ (1 : CMatrix (Fin k))) v w) =
      fee K S.B • (Parity.sectionOp I (S.Rest C a) c e x u m.1 m.2 *ᵥ S.takeOut C a (v w)) := by
  simp only [map_sum,map_smul]
  rw [← Matrix.smul_mulVec,← map_collect]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec]
  refine Finset.sum_congr rfl fun y _ => congrArg (conj (u y) • ·) ?_
  exact Finset.sum_congr rfl fun s _ => S.takeOut_mark C a c e s (x,y) m v w

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
