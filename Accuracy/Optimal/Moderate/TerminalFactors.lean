import Accuracy.Optimal.Moderate.Tape
import Accuracy.Optimal.Moderate.FrameMean

/-! # Pulling the two end marks back to the raw circuit -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {C : Protocol k n} {t s : Fin n}
  {X Y : Finset (Fin n)} {A B : Location k n}


variable [NeZero k]

def reset (r : Record k) : CMatrix (Private k) := Matrix.single (vacuum k) (.inl r) 1

theorem collapse_lift (G : Geometry k) (d : Bit) (x : Pair k) :
    collapse G d x * G.liftMatrix = reset (d,x) := by
  ext i j
  by_cases hi : i = vacuum k
  · subst i
    have h := congrArg (fun N => N x j) (G.decode_lift d)
    simpa [collapse,reset,Matrix.single_apply,Matrix.mul_apply,selectColour,eq_comm]
      using h
  · simp [Matrix.mul_apply,collapse,hi,Ne.symm hi,reset]

theorem reset_pair (r j : Record k) : (reset r)ᴴ * reset j = matrixUnit (r,j) := by
  simp [reset, matrixUnit]

def pins (D : Fin n → Geometry k) (t s : Fin n) (x y : Pair k) : PrivateFactors k n :=
  update (update (fun z => (D z).liftMatrix) s (reset (1,y))) t (reset (0,x))

theorem pin_filter (D : Fin n → Geometry k) (h : t ≠ s) (x y : Pair k) (u : State C) :
    twoRead D t s x y (act C (fun z => (D z).liftMatrix) u) =
      act C (pins D t s x y) u := by
  rw [twoRead,resolve,resolve,act_record,act_record,update_of_ne h,collapse_lift,collapse_lift]
  rfl

theorem pins_pair (D : Fin n → Geometry k) (h : t ≠ s) (m l q : Pair k) :
    (fun z => (pins D t s (m.1,l.1) (l.1,q.1) z)ᴴ *
      pins D s t (q.2,l.2) (l.2,m.2) z) =
    traceFactors (fun z => (D z).Z)
      (update (update (emptyTape k n) s (some (plusB.entry q l))) t (some (plusA.entry l m))) := by
  funext z
  by_cases ht : z = t
  · subst z
    simp only [pins,traceFactors,update_self,update_of_ne h,Option.elim_some,reset_pair]
    rfl
  by_cases hs : z = s
  · subst z
    simp only [pins,traceFactors,update_self,update_of_ne h.symm,Option.elim_some,reset_pair]
    rfl
  simp only [pins,traceFactors,update_of_ne ht,update_of_ne hs,emptyTape,
    Option.elim_none,Geometry.gram_metric]

omit [NeZero k] in
theorem layout_metric (A B : Location k n) :
    (fun z => (layout A B z).Z) = pairMetrics B.slots A.G.Z B.G.Z := by
  funext z
  simp [layout,pairMetrics,apply_ite Geometry.Z]

theorem readTape_raw (p : ℝ) (A B : Location k n) (m u : Pair k) (z : Tape k n) :
    readTape C (data C p A B) (pairMetrics B.slots A.G.Z B.G.Z) m u z =
    observe (unitEntry m) (unitEntry u) (stripped C p A.raw B.raw 0 0)
      (act C (traceFactors (fun z => (layout A B z).Z) z)
        (exchange C (stripped C p A.raw B.raw 1 0))) := by
  rw [layout_metric,raw_observe]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
