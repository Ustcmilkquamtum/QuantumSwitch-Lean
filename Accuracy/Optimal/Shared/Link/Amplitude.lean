import Accuracy.Optimal.Shared.Link.Queries
import Accuracy.Optimal.Precision.Capture

/-! # Degree accounting for a complete adaptive run and an arbitrary static slice -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision Precision.World

variable {k K n : ℕ}

theorem mixed_amp {E : Type} [Fintype E] [DecidableEq E] {T X Y : Register}
    (C : Comb T X Y n) (A : Fin n → Haar.Frame E → CMatrix T)
    (hA : ∀ t x y, Mixed 1 (fun p => A t p x y))
    (a : C.env) (y : Y) (x : X) :
    Mixed n (fun p => C.amp (fun t => A t p) a y x) := by
  induction C with
  | finish _ _ _ => exact Mixed.const _ _
  | @step X Y n R U hu C ih =>
    simp only [Comb.amp,Matrix.mul_apply,Matrix.kroneckerMap_apply]
    apply Mixed.sum
    intro z _
    refine (ih (fun t => A t.succ) (fun t => hA t.succ) a y z).mul ?_
    exact Mixed.sum _ fun q _ => ((hA 0 z.1 q.1).mul_const _).mul_const _

variable [NeZero k] [NeZero K] (w : World k K) (a : Tag K) (G : Geometry k) (O : Angles k K)
  {C : Precision.Circuit k K n} {X Y : Type} [Fintype X] (S : Capture C X) (p : Trial K)

theorem source_entry (e : Precision.Trace C) (y z : WireOut k K) :
    Mixed n (fun V : Basis k => source C G O (frames (update w (T a) V)) e y z) :=
  mixed_amp C (fun s V => fills G O (frames (update w (T a) V)) s (e.1 s))
    (fun s => fills_entry w a G O s (e.1 s)) e.2 y z

theorem field_entry (u : WireOut k K × Capture.Hidden k X) :
    Mixed n (fun V : Basis k => (S.wave G O p).field (update w (T a) V) u) :=
  Mixed.sum Finset.univ fun e _ => (Mixed.sum Finset.univ fun r _ =>
    ((source_entry w a G O (C:=C) e u.1 r.1).mul_const
      ((1 : CMatrix (Fin k)) u.2.2 r.2)).mul_const (input k p r)).scale (S.W u.2.1 e)

theorem slice_entry (M : Matrix Y (WireOut k K × Capture.Hidden k X) ℂ) (y : Y) :
    Mixed n (fun V : Basis k =>
      Film.act M (S.wave G O p).field (update w (T a) V) y) :=
  Mixed.sum Finset.univ fun u _ => (field_entry w a G O S p u).scale (M y u)

end QuantumSwitch.Accuracy.Optimal.Shared.Link
