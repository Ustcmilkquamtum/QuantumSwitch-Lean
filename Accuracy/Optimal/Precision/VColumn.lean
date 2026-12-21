import Accuracy.Optimal.Precision.TakeA
import Accuracy.Optimal.Precision.DirectMean

/-! # The partial A transfer against the derivative of the full output wave -/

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
variable (p : Trial K) (I : Finset (Fin q)) (c e : Bit)
  (J : Readout k (S.Rest C a)) (w : World k K) (V : Basis k)

omit [NeZero k] in
theorem weighted_exchange {T X : Type} [Fintype T] (b : ℂ) (u : Fin k → ℂ)
    (f : Fin k → Fin q → T → X → ℂ) :
    (∑ y, conj (u y) • (b • ∑ s ∈ I, ∑ m, f y s m)) =
      b • ∑ m, ∑ y, conj (u y) • ∑ s ∈ I, f y s m := by
  rw [Finset.sum_comm (s := Finset.univ (α := T)) (t := Finset.univ (α := Fin k)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm,← Finset.smul_sum,Finset.sum_comm (s := I)]

theorem takeOut_v (x : Fin k) (u : Fin k → ℂ) :
    S.takeOut C a (∑ y, conj (u y) • S.vRow C a p I c e (x,y)
        (Function.update w (World.A K) V)) =
      (k:ℂ)⁻¹ • fee K S.B • (∑ i : Fin k, ∑ j : Fin k,
        Parity.sectionOp I (S.Rest C a) c e x u i j *ᵥ
        fun r => Haar.D (c,i) (e,j) (fun U => S.fixedField C a p w U r) V) := by
  simp only [vRow,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  rw [weighted_exchange,map_smul,map_sum,Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.field_deriv C a p w V c e (i,j)]
  simpa only [Finset.smul_sum] using congrArg ((k:ℂ)⁻¹ • ·) (S.takeOut_sum C a c e I x (i,j) u
    (((S.capture C a).wave S.G S.O p).pulse (World.A K) c e (i,j)) (Function.update w (World.A K) V))

theorem vPoint (z : J.labels) (x : Fin k) :
    weight (Film.act (S.observe C a J z)
      (∑ y, conj (J.dir z y) • S.vRow C a p I c e (x,y))
        (Function.update w (World.A K) V)) =
      (‖fee K S.B‖^2/(k:ℝ)^2) * weight (J.apply z (∑ i : Fin k, ∑ j : Fin k,
        Parity.sectionOp I (S.Rest C a) c e x (J.dir z) i j *ᵥ
        fun y => Haar.D (c,i) (e,j) (fun U => S.fixedField C a p w U y) V)) := by
  rw [Film.act_at,takeOut_measure]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply]
  rw [S.takeOut_v C a p I c e w V x,Readout.apply,Matrix.mulVec_smul,Matrix.mulVec_smul,
    weight_scale,weight_scale,norm_inv,Complex.norm_natCast]
  rw [Readout.apply,inv_pow,div_eq_mul_inv]
  ring

theorem vPrice :
    (∑ x, S.priceAt C a J (fun y => S.vRow C a p I c e (x,y))
      (Function.update w (World.A K) V)) =
      (‖fee K S.B‖^2/(k:ℝ)^2) * J.subBill I c e (S.fixedField C a p w) V := by
  simp only [priceAt,S.vPoint C a p I c e J w V,Readout.subBill,Finset.mul_sum]
  rw [Finset.sum_comm]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
