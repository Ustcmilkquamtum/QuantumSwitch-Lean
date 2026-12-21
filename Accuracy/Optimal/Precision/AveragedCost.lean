import Accuracy.Optimal.Precision.Film

/-!
# Upper bounds on the averaged cost

A pointwise upper bound is kept along with its integrability proof.
Only the final physical costs need their own measurability arguments.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

variable [NeZero k]

def CostsAtMost (f : World k K → ℝ) (a : ℝ) : Prop :=
  ∃ g : World k K → ℝ, Integrable g (World.law k K) ∧
    (∀ w, f w ≤ g w) ∧ (∫ w, g w ∂World.law k K) ≤ a

namespace CostsAtMost

variable {f g u : World k K → ℝ} {a b d : ℝ}

theorem of_integral (hi : Integrable f (World.law k K))
    (he : (∫ w, f w ∂World.law k K) ≤ a) : CostsAtMost f a :=
  ⟨f,hi,fun _ => le_rfl,he⟩

theorem uniform (h : ∀ w, f w ≤ a) : CostsAtMost f a :=
  ⟨fun _ => a,integrable_const _,h,by simp⟩

theorem reduce (hf : CostsAtMost f a) (h : ∀ w, g w ≤ f w) : CostsAtMost g a := by
  obtain ⟨p,hp,hi,hb⟩ := hf
  exact ⟨p,hp,fun w => (h w).trans (hi w),hb⟩

theorem mono (hf : CostsAtMost f a) (h : a ≤ b) : CostsAtMost f b := by
  obtain ⟨p,hp,hi,hb⟩ := hf
  exact ⟨p,hp,hi,hb.trans h⟩

theorem add (hf : CostsAtMost f a) (hg : CostsAtMost g b) :
    CostsAtMost (fun w => f w + g w) (a+b) := by
  obtain ⟨p,hp,hi,hb⟩ := hf
  obtain ⟨q,hq,hj,hc⟩ := hg
  exact ⟨_,hp.add hq,fun w => add_le_add (hi w) (hj w),by
    rw [integral_add' hp hq]; exact add_le_add hb hc⟩

theorem sum {I : Type} (D : Finset I) {x : I → World k K → ℝ} {c : I → ℝ}
    (h : ∀ i ∈ D, CostsAtMost (x i) (c i)) :
    CostsAtMost (fun w => ∑ i ∈ D, x i w) (∑ i ∈ D, c i) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact uniform (by simp)
  | @insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_const {I : Type} (D : Finset I) {x : I → World k K → ℝ}
    (h : ∀ i ∈ D, CostsAtMost (x i) a) :
    CostsAtMost (fun w => ∑ i ∈ D, x i w) (D.card * a) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using!
    sum D (c := fun _ => a) h

theorem mul (hf : CostsAtMost f a) (hb : 0 ≤ b) :
    CostsAtMost (fun w => b * f w) (b*a) := by
  obtain ⟨p,hp,hi,ha⟩ := hf
  refine ⟨_,hp.const_mul b,fun w => mul_le_mul_of_nonneg_left (hi w) hb,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ha hb

theorem merge (hf : CostsAtMost f a) (hg : CostsAtMost g b)
    (h : ∀ w, u w ≤ d * (f w + g w)) (hd : 0 ≤ d) :
    CostsAtMost u (d*(a+b)) :=
  ((hf.add hg).mul hd).reduce h

theorem integral (hf : CostsAtMost f a) (hi : Integrable f (World.law k K)) :
    (∫ w, f w ∂World.law k K) ≤ a := by
  obtain ⟨p,hp,h,ha⟩ := hf
  exact (integral_mono hi hp h).trans ha

theorem mass {X : Type} [Fintype X] {x : Film k K X}
    (hf : CostsAtMost (fun w => weight (x w)) a) : x.mass ≤ a :=
  hf.integral x.integrable_weight

end CostsAtMost

end QuantumSwitch.Accuracy.Optimal.Precision
