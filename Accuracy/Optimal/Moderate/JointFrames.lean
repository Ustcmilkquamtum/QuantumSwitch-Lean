import Accuracy.Optimal.Moderate.Cycle
import Accuracy.Lower.Frame.HaarUpper

/-! # Continuity of the two chronological halves in the independent frames -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds
variable {R : Thresholds k} {b : Bit}

variable {Z : Type} [TopologicalSpace Z] {U V : Z → Basis k}

theorem joint_fills (p : ℝ) (A B : Location k n) (hU : Continuous U) (hV : Continuous V)
    (s : Fin n) (e : Private k) (x y : Target k) :
    Continuous (fun z => fills p (A.frame (U z)) (B.frame (V z)) s e x y) := by
  by_cases hs : s ∈ B.slots
  · have he (z : Z) : fills p (A.frame (U z)) (B.frame (V z)) s = query B.G.L p (V z) :=
      ite_eq_left hs
    simp_rw [he]
    exact (query_entry B.G p 0 1 0 0 e x y).continuous.comp hV
  · have he (z : Z) : fills p (A.frame (U z)) (B.frame (V z)) s = query A.G.L p (U z) :=
      ite_eq_right hs
    simp_rw [he]
    exact (query_entry A.G p 0 1 0 0 e x y).continuous.comp hU

theorem joint_active (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (hU : Continuous U) (hV : Continuous V) (b c : Bit) :
    Continuous (fun z => readActive C p (A.frame (U z)) (B.frame (V z)) b c) := by
  have hf := continuous_trajectory C _ (joint_fills p A B hU hV) b c
  apply continuous_pi
  rintro ⟨r,h,a,y⟩
  change Continuous (fun z => ∑ j : Visible k, conj (Lower.Frame.Q b (V z) c j y) *
    trajectory C (fills p (A.frame (U z)) (B.frame (V z))) b c (r,h,a,j))
  exact continuous_finsetSum _ fun j _ =>
    ((Location.continuous_Q b c j y).comp hV).star.mul ((continuous_apply (r,h,a,j)).comp hf)

def contractMap (C : Protocol k n) (D : Fin n → Geometry k) (t s : Fin n) :
    State C →ₗ[ℂ] (Residue C → ℂ) where
  toFun := contraction D t s
  map_add' := by
    intro u v
    have he (i x o : Fin k) : joinEntry D t s i x o (u+v) =
        joinEntry D t s i x o u + joinEntry D t s i x o v := by
      funext a
      simp only [joinEntry,pin,twoRead,map_add,Pi.add_apply]
    simp only [contraction,he,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro r u
    have he (i x o : Fin k) : joinEntry D t s i x o (r • u) =
        r • joinEntry D t s i x o u := by
      funext a
      simp only [joinEntry,pin,twoRead,map_smul,Pi.smul_apply]
    simp only [contraction,he,← Finset.smul_sum,RingHom.id_apply,smul_comm r]

theorem joint_cycle (X Y : Finset (Fin n)) (D : Fin n → Geometry k)
    {u v : Z → State C} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => cycle X Y D (u z) (v z)) := by
  refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => ?_
  by_cases h : reversed X Y t s
  · simp only [ite_eq_left h]
    exact continuous_pairing ((contractMap C D t s).continuous_of_finiteDimensional.comp hu)
      ((contractMap C D s t).continuous_of_finiteDimensional.comp hv)
  · simp only [ite_eq_right h]
    exact continuous_const


end QuantumSwitch.Accuracy.Optimal.Moderate
