import Accuracy.Optimal.Precision.World

/-!
# Joint continuity of the encoded circuit and all endpoint decoders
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

namespace World

variable [NeZero k] {n : ℕ}

theorem cont_answer (a : Tag K) (b c : Bit) (s : Fin 4) (l : Label K)
    (u : External k K) (p : Pair k) :
    Continuous (fun x : World k K => includeAnswer a b s (x l) c u p) := by
  simp only [includeAnswer,beam,Matrix.kroneckerMap_apply,Matrix.of_apply]
  by_cases h : u.1.1 = b
  · simp only [ite_eq_left h]
    exact (cont_axis _ _ _ _ _ _).mul continuous_const
  · simp only [ite_eq_right h]
    exact continuous_const

variable [NeZero K]

theorem cont_fills (G : Geometry k) (O : Angles k K) (s : Fin n)
    (e : Env k K) (y z : Port k K) :
    Continuous (fun x : World k K => fills G O (frames x) s e y z) := by
  by_cases hs : s.val % 2 = 0
  · simp only [fills,ite_eq_left hs,boxA,install,Matrix.mul_apply]
    exact continuous_finsetSum _ fun u _ => (continuous_finsetSum _ fun v _ =>
      (cont_coreA G O _ _ _).mul (cont_twist v u)).mul continuous_const
  · simp only [fills,ite_eq_right hs,boxB,install,Matrix.mul_one,Matrix.mul_apply]
    exact continuous_finsetSum _ fun u _ => (cont_coreB _ _ u).mul continuous_const

theorem cont_source (C : Circuit k K n) (G : Geometry k) (O : Angles k K)
    (e : Trace C) (y z : WireOut k K) :
    Continuous (fun x : World k K => source C G O (frames x) e y z) :=
  continuous_amp C (fun s x => fills G O (frames x) s (e.1 s))
    (fun s => cont_fills G O s (e.1 s)) e.2 y z

theorem cont_decode (C : Circuit k K n) (G : Geometry k) (O : Angles k K)
    (a : Tag K) (b c : Bit) (s : Fin 4) (l : Label K) (e : Trace C) (p : Pair k) :
    Continuous (fun x : World k K => decode (source C G O (frames x))
      (a,b,c) (includeAnswer a b s (x l) c)ᴴ (e,p)) := by
  change Continuous (fun x : World k K =>
    ∑ i, conj (includeAnswer a b s (x l) c i p) *
      runVec (source C G O (frames x)) (initial k a b c) e i)
  apply continuous_finsetSum
  rintro ⟨y,i⟩ _
  simp only [run_initial]
  exact (cont_answer _ _ _ _ _ _ _).star.mul
    (continuous_const.mul (cont_source C G O e y _))

omit [NeZero K] in
theorem integrable {ι : Type} [Fintype ι] {u : World k K → ι → ℂ}
    (h : ∀ i, Continuous (fun x => u x i)) : Integrable u (law k K) :=
  (continuous_pi h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end World

end QuantumSwitch.Accuracy.Optimal.Precision
