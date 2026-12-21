import Accuracy.Optimal.Precision.PairMap
import Accuracy.Optimal.Moments.Targets

/-!
# The chain of selected private A tests

The accessible input may already be entangled with the reference held
in the initial memory. Both private updates are fixed independently of
the answer frame. The step matrices are defined by the physical Kraus
operators, then identified with the slots used in the moment estimates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 2048

variable {X Y E : Register} {q : ℕ}

structure Recording (k K q : ℕ) where
  live : Fin (q+1) → Register
  mid : Fin q → Register
  A : (s : Fin q) → ADevice k K (live s.castSucc) (mid s)
  B : (s : Fin q) → BDevice k K (mid s) (live s.succ)
  isoA : ∀ s, (A s)ᴴ * A s = 1
  isoB : ∀ s, (B s)ᴴ * B s = 1

namespace Recording

variable (R : Recording k K q) (P : Deck (Device k K) X Y E q)

def valid (G : Geometry k) : Prop := ∀ s, Compatible (R.A s) G

abbrev initialSpace (R : Recording k K q) (P : Deck (Device k K) X Y E q) := P.live 0 × R.live 0

def run (A B : Basis k → Box k K) (v : initialSpace R P → ℂ) : Chain k q where
  X s := (P.live s).tensor (R.live s)
  start := v
  step s U := (P.gate s).interaction (A U) (B U) (R.A s) (R.B s)

variable [NeZero k] [NeZero K]

def chain (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (v : initialSpace R P → ℂ) : Chain k q :=
  R.run P (fun V => boxA G O { F with VA := V }) (fun _ => boxB F) v

abbrev stepRoute (F : Frames k K) (s : Fin q) :=
  (P.gate s).route F.T (boxB F) (R.A s) (R.B s)

theorem ready (F : Frames k K) (s : Fin q) : (R.stepRoute P F s).Ready :=
  (P.gate s).route_ready _ (R.isoA s) (boxB_iso F) (R.isoB s)

def split (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (v : initialSpace R P → ℂ) : (R.chain P G O F v).Split where
  slot s := (R.stepRoute P F s).slot G O
  iso s := Route.slot_iso _ (R.ready P F s) _ _
  same s V := ((Route.eval_eq (R.stepRoute P F s) G O V).trans
    ((P.gate s).execute_interaction G O { F with VA := V } (R.A s) (R.B s))).symm

theorem local_one {G : Geometry k} (O : Angles k K) (F : Frames k K)
    (v : initialSpace R P → ℂ) (hv : R.valid G) {z : ℝ}
    (hz : Bound (z^2) (metric G)) (s : Fin q) :
    ((R.split P G O F v).slot s).Local 1 z :=
  Route.local_bound _ (R.ready P F s) O
    (Route.aligned_of_branch _ ((P.gate s).route_branch F.T (boxB F) (R.B s) (hv s))) hz

theorem local_bound {G : Geometry k} (O : Angles k K) (F : Frames k K)
    (v : initialSpace R P → ℂ) (hv : R.valid G) {z : ℝ} (hz₀ : 0 ≤ z)
    (hz : Bound (z^2) (metric G)) {A : ℝ} (hA : 1 ≤ A) (s : Fin q) :
    ((R.split P G O F v).slot s).Local A z := by
  have h := R.local_one P O F v hv hz s
  refine ⟨fun c => (h.fresh c).mono ?_, h.metric.mono ?_, h.test⟩
  · exact div_le_div_of_nonneg_right hA (by positivity)
  · exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hz₀) (by positivity)) _

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
