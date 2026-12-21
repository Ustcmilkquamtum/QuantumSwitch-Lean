import Accuracy.Optimal.Precision.World
import Accuracy.Optimal.Precision.Transfer

/-!
# Changing a visible column at one stage of a physical channel

The changed output has a single public column in the target group.
The private pair retains the source group. We keep the two payloads
arbitrary so that the same computation applies to a filtered B change.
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

def activeFrame (T : Links k K) (V : Basis k) (a : Tag K) (b : Bit) :=
  if b = 0 then T a else V

def atGroup (u : Code k K) := u.2.2.1

def focus (a : Tag K → Prop) (b d : Bit) (u : Code k K) : Prop :=
  a u.1 ∧ b = u.2.1 ∧ d = atGroup u

instance focus_dec (a : Tag K → Prop) [DecidablePred a] (b d : Bit) (u : Code k K) :
    Decidable (focus a b d u) := by unfold focus; infer_instance

def flash (T : Links k K) (V : Basis k) (s : Fin 4) (P : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k) : Dark k K :=
  fun e => Matrix.of fun y u =>
    if focus a b d u then bell k *
      (axis u.1 (stage b s) (activeFrame T V u.1 b) c p.1 y * P u p.2 e)
    else 0

theorem stage_inj {s : Fin 4} (hs : s ≠ 1) (b r : Bit) : stage b s = stage r s ↔ b = r := by
  fin_cases b <;> fin_cases r <;> simp [stage,hs,Ne.symm hs]

theorem flash_match (T : Links k K) (V : Basis k) {s : Fin 4} (hs : s ≠ 1) (u v : Code k K)
    (b c : Bit) (i j : Fin k) :
    overlap (screen T V s u i) (axis v.1 (stage b s) (activeFrame T V v.1 b) c j) =
      if u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c ∧ i = j then 1 else 0 := by
  by_cases ha : u.1 = v.1
  · by_cases hb : u.2.1 = b
    · simp [screen,activeFrame,ha,hb,atGroup]
    · simp [screen,axis_pair,stage_inj hs,hb]
  · simp [screen,axis_pair,ha]

theorem flash_pull (T : Links k K) (V : Basis k) {s : Fin 4} (hs : s ≠ 1) (P Q : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k) (u v : Code k K) :
    (∑ e, ∑ y, conj (emission T V s P e y u) * flash T V s Q a b c d p e y v) =
      if focus a b d v ∧ u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c
      then (k : ℂ)⁻¹ * overlap (P u p.1) (Q v p.2) else 0 := by
  by_cases hv : focus a b d v
  · simp only [emission,flash,Matrix.of_apply,hv,ite_true,true_and]
    rw [simple_pair _ _ _ _ _ p.1,conj_bell,bell_sq]
    simp only [flash_match T V hs]
    by_cases h : u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c
    · simp [h.1,h.2.1,h.2.2,ite_mul]
    · have hn (i : Fin k) : ¬ (u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c ∧ i = p.1) :=
        fun hi => h ⟨hi.1,hi.2.1,hi.2.2.1⟩
      simp [hn,h]
  · simp [flash,hv]

theorem flash_alter (T : Links k K) (V : Basis k) (s : Fin 4) (P : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k) (D : CMatrix (Record k))
    (e : Record k) (y : Port k K) (u : Code k K) :
    (∑ f, D e f * flash T V s P a b c d p f y u) =
      flash T V s (after D P) a b c d p e y u := by
  by_cases h : focus a b d u
  · simp only [flash,Matrix.of_apply,ite_eq_left h,after,Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [flash,h]

end QuantumSwitch.Accuracy.Optimal.Precision
