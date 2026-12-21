import Accuracy.Optimal.Shared.Dark.Space
import Accuracy.Optimal.Precision.GoodTail

/-! # Norm of a captured response with one exceptional physical call -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

theorem raw_le [NeZero k] {K n : ℕ} [NeZero K] {C : Precision.Circuit k K n}
    {X : Type} [Fintype X] (S : Capture C X) (p : Trial K) (G : Geometry k)
    (O : Angles k K) (F : Frames k K) (r : Fin n) (M : Box k K) {d : ℝ}
    (hd : Bound d (Iso.expose M)) :
    weight (S.emit p (atCall C (fills G O F) r M)) ≤ d := by
  let b : Base (Device k K) (Env k K) n := ⟨fills G O F,fills_iso G O F⟩
  let e : Unit × Port k K ≃ Port k K := ⟨Prod.snd,(fun x => ((),x)),fun _ => rfl,fun _ => rfl⟩
  have hr : Bound d (rowTable (T:=Device k K) (fun _ : Unit => M)) :=
    hd.permute e (Equiv.refl _)
  let u := Dark.run C (input k p) (update b.family r M)
  let v := Dark.run C (input k p) b.family
  have hh := row_estimate (u:= fun _ : Unit => u) (v:=fun _ => v) (C:=C) (R:=Fin k)
    (s:=r) (b:=b) hr (fun _ => Dark.run_replace C (input k p) b r M (A:=b.family)
      (fun _ _ => rfl))
  rw [Dark.emit_eq]
  change weight (Dark.expand C p (Precision.physical C (update b.family r M))) ≤ _
  rw [Dark.expand_run]
  have hi : weight (input k p) = 1 := initial_weight _ _ _
  simpa [u,v,Dark.run_weight,hi] using hh

end QuantumSwitch.Accuracy.Optimal.Shared.Good
