import Accuracy.Lower.Frame.Align
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint continuity in both output frames

The mixed response uses independent physical frames. Joint continuity
on their compact product gives integrability for interchanging the
order of the two Haar averages.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {T X Y : Register} {k n : ℕ} {C : Protocol k n} {J : Type} [TopologicalSpace J]

theorem continuous_amp (C : Comb T X Y n) (A : Fin n → J → CMatrix T)
    (hA : ∀ t x y, Continuous (fun p => A t p x y))
    (a : C.env) (y : Y) (x : X) :
    Continuous (fun p => C.amp (fun t => A t p) a y x) := by
  induction C with
  | finish _ _ _ => exact continuous_const
  | @step X Y n R U hu C ih =>
    simp only [Comb.amp, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    apply continuous_finsetSum
    intro z _
    refine (ih (fun t => A t.succ) (fun t => hA t.succ) a y z).mul ?_
    exact continuous_finsetSum _ fun q _ => ((hA 0 z.1 q.1).mul continuous_const).mul continuous_const

theorem continuous_trajectory (C : Protocol k n) (F : J → Fills k n)
    (hF : ∀ t e x y, Continuous (fun p => F p t e x y)) (b a : Bit) :
    Continuous (fun p => trajectory C (F p) b a) := by
  apply continuous_pi
  rintro ⟨i,h,z,y⟩
  simp_rw [trajectory_apply C _ _ _ i h z y]
  exact continuous_const.mul (continuous_amp C (fun t p => F p t (h t))
    (fun t => hF t (h t)) z y (b,0,a,i))

theorem continuous_pairing {U : Type} [Fintype U] {f g : J → U → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => overlap (f p) (g p)) :=
  continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp hf).star.mul ((continuous_apply x).comp hg)

namespace Location

variable {V U : J → Basis k}

theorem continuous_family [NeZero k] (B A : Location k n)
    (hV : Continuous V) (hU : Continuous U) (s : Fin n) (e : Private k) (x y : Target k) :
    Continuous (fun p => (B.frame (V p)).family (A.frame (U p)) s e x y) := by
  by_cases hs : s ∈ B.slots
  · have he (p : J) : (B.frame (V p)).family (A.frame (U p)) s = B.G.kraus (V p) :=
      ite_eq_left hs
    simp_rw [he]
    exact (B.G.slope_entry 0 1 0 0 e x y).continuous.comp hV
  · have he (p : J) : (B.frame (V p)).family (A.frame (U p)) s = A.G.kraus (U p) :=
      ite_eq_right hs
    simp_rw [he]
    exact (A.G.slope_entry 0 1 0 0 e x y).continuous.comp hU

theorem continuous_reduced_joint [NeZero k] (C : Protocol k n) (B A : Location k n)
    (hV : Continuous V) (hU : Continuous U) (b c : Bit) :
    Continuous (fun p => reduced C (B.frame (V p)) (A.frame (U p)) b c) := by
  have hf := continuous_trajectory C _ (continuous_family B A hV hU) b c
  apply continuous_pi
  rintro ⟨r,h,a,y⟩
  change Continuous (fun p => ∑ j : Visible k, conj (Q b (V p) c j y) *
    trajectory C ((B.frame (V p)).family (A.frame (U p))) b c (r,h,a,j))
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_Q b c j y).comp hV).star.mul ((continuous_apply (r,h,a,j)).comp hf)

theorem continuous_reply_joint [NeZero k] (C : Protocol k n) (B A : Location k n)
    (hV : Continuous V) (hU : Continuous U) (b : Bit) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) :
    Continuous (fun p => reply C (B.frame (V p)) (A.frame (U p)) b 0 1 I P D) :=
  continuous_pairing (continuous_reduced_joint C B A hV hU b 0)
    ((correlation C B A 0 1 I false D P).continuous_of_finiteDimensional.comp
      (continuous_reduced_joint C B A hV hU b 1))

theorem continuous_forward [NeZero k] (C : Protocol k n) (A B : Location k n)
    (hU : Continuous U) (hV : Continuous V) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) :
    Continuous (fun p => forward C (A.frame (U p)) (B.frame (V p)) I P D) :=
  continuous_pairing (continuous_reduced_joint C B A hV hU 0 0)
    ((correlation C A B 0 1 I true P D).continuous_of_finiteDimensional.comp
      (continuous_reduced_joint C B A hV hU 0 1))

theorem continuous_mixed [NeZero k] (C : Protocol k n) (A B : Location k n)
    (hU : Continuous U) (hV : Continuous V) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) :
    Continuous (fun p => mixed C (A.frame (U p)) (B.frame (V p)) I P D) :=
  (continuous_reply_joint C B A hV hU 0 I D P).add
    (continuous_forward C A B hU hV I P D)

end Location
end QuantumSwitch.Accuracy.Lower.Frame
