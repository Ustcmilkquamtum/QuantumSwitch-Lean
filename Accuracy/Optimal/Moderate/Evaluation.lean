import Accuracy.Optimal.Moderate.PathFold

/-!
# Finite polynomial expectations

Track continuity together with the evaluated value. This permits both
finite summation under the integral and comparison on the support.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

structure Evaluation (law : Law k) (f : Draw k → ℂ) (z : ℂ) : Prop where
  continuous : Continuous f
  eval : law.mean f = z

namespace Evaluation
variable {law : Law k} {f : Draw k → ℂ} {z : ℂ}

theorem sum {I : Type} [Fintype I] {F : I → Draw k → ℂ} {Z : I → ℂ}
    (h : ∀ i, Evaluation law (F i) (Z i)) :
    Evaluation law (fun x => ∑ i, F i x) (∑ i, Z i) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).continuous,?_⟩
  rw [law.mean_sum _ (f := F) (fun i _ => (h i).continuous)]
  exact Finset.sum_congr rfl fun i _ => (h i).eval

theorem mul (h : Evaluation law f z) (a : ℂ) :
    Evaluation law (fun x => a * f x) (a*z) :=
  ⟨continuous_const.mul h.continuous,by rw [law.mean_const_mul,h.eval]⟩

theorem val {w : ℂ} (h : Evaluation law f z) (he : z = w) : Evaluation law f w := he ▸ h

theorem upper (h : Evaluation law f z) {b : ℝ} (hf : ∀ x, Good x → (f x).re ≤ b) :
    z.re ≤ b := by
  rw [← h.eval]
  exact law.mean_le h.continuous hf

theorem tested (h : Evaluation law f z) {b : ℝ} (hf : ∀ x, Good x → ‖f x‖ ≤ b) :
    z.re ≤ b := h.upper fun x hx => (Complex.re_le_norm _).trans (hf x hx)

end Evaluation

variable [NeZero k]
namespace Experiment

variable (E : Experiment D X Y p ε α)

theorem sampled (m u : Pair k) (P : RecordOp k n) :
    Evaluation E.law (E.sample m u P) (E.law.mean (E.sample m u P)) :=
  ⟨(E.sample_smooth _ _ _).continuous,rfl⟩

theorem eval_mixed (m u : Pair k) (P : RecordOp k n) (l r : Pair k) :
    Evaluation E.law (fun x => coord x 0 l * conj (coord x 0 r) * E.sample m u P x)
      (E.mixed m u P l r) := by
  refine ⟨?_,?_⟩
  · exact ((linearEntry_smooth true 0 l).continuous.mul
      (linearEntry_smooth false 0 r).continuous).mul (E.sample_smooth _ _ _).continuous
  · simp only [mul_assoc]
    rfl

theorem eval_entrance (m u : Pair k) :
    Evaluation E.law (fun x => tester x m u * E.sample m u 1 x) (E.entrance m u) := by
  refine ⟨?_,?_⟩
  · exact ((linearEntry_smooth false 1 m).continuous.mul
      (linearEntry_smooth false 2 u).continuous).mul (E.sample_smooth _ _ _).continuous
  · simp only [tester,Matrix.of_apply,mul_assoc]
    rfl


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
