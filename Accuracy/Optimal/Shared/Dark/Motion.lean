import Accuracy.Optimal.Shared.Dark.Change

/-! # Differentiating a B derivative before the private isometry -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame
open Precision Precision.World

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n : ℕ} {X : Type} [Fintype X] (C : Precision.Circuit k K n)

variable [NeZero k] [NeZero K]
  (G : Geometry k) (O : Angles k K) (c d : Bit) (m : Pair k)

def once (s : Fin n) (w : World k K) : Fin n → Box k K :=
  update (fills G O (World.frames w)) s (step G O w c d s m)

def same (s : Fin n) (w : World k K) : Fin n → Box k K :=
  update (fun t => step G O w c d t m) s 0

def mate (s : Fin n) (w : World k K) : Fin n → Box k K :=
  update (fun t => step G O w d c t m.swap) s (step G O w d d s (m.2,m.2))

theorem once_motion (h : c ≠ d) (s t : Fin n) (e : Env k K) (y x : Port k K) :
    Motion (B K) c d m (fun w => once G O c d m s w t e y x)
      (fun w => same G O c d m s w t e y x)
      (fun w => mate G O c d m s w t e y x) := by
  by_cases ht : t = s
  · subst t
    simp only [once,same,mate,update_self]
    exact step_motion G O c d h s m e y x
  simp only [once,same,mate,update_of_ne ht]
  exact motion_fills (B K) G O c d m t e y x

def plus (w : World k K) : Operators C :=
  ∑ s, differentiate C (once G O c d m s w) (same G O c d m s w)

def back (w : World k K) : Operators C :=
  ∑ s, differentiate C (once G O c d m s w) (mate G O c d m s w)

theorem sweep_motion (h : c ≠ d) (e : Trace C) (y x : WireOut k K) :
    Motion (B K) c d m (fun w => sweep C (B K) G O (World.frames w) c d m e y x)
      (fun w => plus C G O c d m w e y x) (fun w => back C G O c d m w e y x) := by
  have he (w : World k K) : sweep C (B K) G O (World.frames w) c d m =
      ∑ s, Precision.physical C (once G O c d m s w) := rfl
  simp only [he,plus,back,Finset.sum_apply,Matrix.sum_apply]
  exact Motion.sum _ fun s _ =>
    motion_physical C (X := once G O c d m s)
      (A := same G O c d m s) (H := mate G O c d m s)
      (once_motion G O c d m h s) e y x

variable {C} (S : Capture C X) (p : Trial K)

theorem pulse_motion (h : c ≠ d) (u : WireOut k K × Capture.Hidden k X) :
    Motion (B K) c d m (fun w => (S.wave G O p).pulse (B K) c d m w u)
      (fun w => S.emit p (plus C G O c d m w) u)
      (fun w => S.emit p (back C G O c d m w) u) :=
  S.emit_motion (L := fun w => sweep C (B K) G O (World.frames w) c d m)
    (M := plus C G O c d m) (N := back C G O c d m)
    (sweep_motion C G O c d m h) p u

open Precision.Film

def backFilm (h : c ≠ d) : Film k K (WireOut k K × Capture.Hidden k X) :=
  ⟨fun w => S.emit p (back C G O c d m w),continuous_pi fun u =>
    (pulse_motion G O c d m S p h u).reverse⟩

theorem pulse_duet (h : c ≠ d) (P : CMatrix (WireOut k K × Capture.Hidden k X)) :
    let x := S.wave G O p
    (x.pulse (B K) c d m).duet (act P (x.pulse (B K) c d m)) =
      (backFilm G O c d m S p h).duet (act P x.field) := by
  let z : Film k K (WireOut k K × Capture.Hidden k X) :=
    ⟨fun w => S.emit p (plus C G O c d m w),continuous_pi fun u =>
      (pulse_motion G O c d m S p h u).forward⟩
  have hm : Moves (B K) c d m ((S.wave G O p).pulse (B K) c d m)
      z (backFilm G O c d m S p h) := pulse_motion G O c d m S p h
  exact hm.adjoint (((S.wave G O p).law (B K) c d m).act P)

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
