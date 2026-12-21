import Accuracy.Optimal.Precision.VColumn
import Accuracy.Optimal.Precision.SteerComb

/-! # Averaging the derivative row on one common A frame -/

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
variable (p : Trial K) (I : Finset (Fin q))
  (J : Readout k (S.Rest C a)) (w : World k K) (V : Basis k)

variable {D : ℝ} {c e : Bit}

theorem v_bound (h : S.Sees C a D) (hne : c ≠ e) :
    (∑ x, S.directed C a J (fun y => S.vRow C a p I c e (x,y))) ≤
      ‖fee K S.B‖^2*D*(k:ℝ)^2*load q k^2 := by
  let f := fun x y => S.vRow C a p I c e (x,y)
  let g := fun w => ∑ x, S.priceAt C a J (f x) w
  let b := ‖fee K S.B‖^2*D*(k:ℝ)^2*load q k^2
  have hi : Integrable g (World.law k K) :=
    integrable_finsetSum _ fun x _ => S.price_int C a J (f x)
  have hn (w) : 0 ≤ ∫ V, g (Function.update w (World.A K) V) ∂unitaryHaarMeasure :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => S.price_nn C a J _ _
  have hb (w) : (∫ V, g (Function.update w (World.A K) V) ∂unitaryHaarMeasure) ≤ b := by
    unfold g f
    simp only [S.vPrice C a p I c e J w,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ((h p w I J c e hne).2)
      (by positivity : 0 ≤ ‖fee K S.B‖^2/(k:ℝ)^2)).trans_eq ?_
    unfold b
    conv_lhs => rw [← load_id (k := k) q]
    have h₀ : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  rw [S.price_sum C a J f,World.integrate_at (World.A K) hi]
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hn) (integrable_const b)
    (Filter.Eventually.of_forall hb)).trans_eq (by simp [b])

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
