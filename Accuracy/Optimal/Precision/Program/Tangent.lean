import Accuracy.Optimal.Precision.StageRun

/-!
# Differentiating a causal prefix

A single recurrence collects every earlier B insertion exactly once.
The isometric suffix carries the prefix derivative to the operator
sum in the full output space.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

variable {X : Type} [Fintype X] (P : TwoStage q X)
  (N : P.Second) (v : P.live 0 → ℂ)

def tangent : (t : Fin (q+1)) → P.live t → ℂ :=
  Fin.induction (motive := fun t => P.live t → ℂ)
    0 (fun i u => N i *ᵥ (P.A i *ᵥ P.run P.A P.B v i.castSucc) +
      P.B i *ᵥ (P.A i *ᵥ u))

theorem tangent_step (i : Fin q) :
    tangent P N v i.succ = N i *ᵥ (P.A i *ᵥ P.run P.A P.B v i.castSucc) +
      P.B i *ᵥ (P.A i *ᵥ tangent P N v i.castSucc) := by
  rw [tangent,Fin.induction_succ]

theorem before_B (i : Fin q) :
    P.output v = P.between i *ᵥ (P.A i *ᵥ P.run P.A P.B v i.castSucc) := by
  rw [P.output_at v i.castSucc,P.suffix_cast,Matrix.mulVec_mulVec]

theorem insertion (i : Fin q) :
    (P.siteB i).insert (N i) *ᵥ P.output v =
      P.suffix i.succ *ᵥ (N i *ᵥ (P.A i *ᵥ P.run P.A P.B v i.castSucc)) := by
  rw [before_B P v i]
  change (P.siteB i).insert (N i) *ᵥ ((P.siteB i).before *ᵥ _) = _
  rw [Matrix.mulVec_mulVec _ ((P.siteB i).insert _),Filtration.Site.insert_before,
    ← Matrix.mulVec_mulVec]
  rfl

def earlier (t : Fin (q+1)) : Finset (Fin q) := Finset.univ.filter (fun i => i.val < t.val)

theorem earlier_succ (i : Fin q) :
    earlier i.succ = Insert.insert i (earlier i.castSucc) := by
  ext j
  simp only [earlier,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,
    Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
  omega

theorem transport (t : Fin (q+1)) :
    P.suffix t *ᵥ tangent P N v t =
      ∑ i ∈ earlier t, (P.siteB i).insert (N i) *ᵥ P.output v := by
  induction t using Fin.induction with
  | zero =>
    rw [show earlier (0 : Fin (q+1)) = ∅ by ext; simp [earlier],
      Finset.sum_empty,show tangent P N v 0 = 0 by rfl,Matrix.mulVec_zero]
  | succ i ih =>
    rw [tangent_step,Matrix.mulVec_add,earlier_succ,Finset.sum_insert
      (by simp [earlier]),insertion,← ih,TwoStage.suffix_cast,TwoStage.between]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem transport_mid (i : Fin q) :
    P.between i *ᵥ (P.A i *ᵥ tangent P N v i.castSucc) =
      ∑ j ∈ Finset.Iio i, (P.siteB j).insert (N j) *ᵥ P.output v := by
  have he : earlier i.castSucc = Finset.Iio i := by ext; simp [earlier]
  rw [Matrix.mulVec_mulVec,← P.suffix_cast,transport,he]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
