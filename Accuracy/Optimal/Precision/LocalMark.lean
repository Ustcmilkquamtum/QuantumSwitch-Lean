import Accuracy.Optimal.Precision.Filtration

/-!
# Adapted operations and zero pullback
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

namespace Filtration

variable {X : Type} [Fintype X] {F : Filtration X} {s t : ℕ}
    {A B : CMatrix X} {v w : X → ℂ}

theorem Local.mono (ha : F.Local s A) (h : s ≤ t) : F.Local t A :=
  fun i hi => ha i (h.trans hi)

theorem Local.star (ha : F.Local s A) : F.Local s Aᴴ := by
  intro u h
  simpa only [Matrix.conjTranspose_mul,F.self] using
    congrArg Matrix.conjTranspose (ha u h).symm

theorem Local.mul (ha : F.Local t A) (hb : F.Local t B) : F.Local t (A*B) := by
  intro u h
  rw [Matrix.mul_assoc,hb u h,← Matrix.mul_assoc,ha u h,Matrix.mul_assoc]

theorem Local.add (ha : F.Local t A) (hb : F.Local t B) : F.Local t (A+B) := by
  intro u h
  rw [Matrix.add_mul,Matrix.mul_add,hb u h,ha u h]

theorem Local.scale (ha : F.Local t A) (z : ℂ) : F.Local t (z • A) := by
  intro u h
  rw [Matrix.smul_mul,Matrix.mul_smul,ha u h]

theorem Local.sum {I : Type} (a : Finset I) {M : I → CMatrix X}
    (h : ∀ i ∈ a, F.Local s (M i)) : F.Local s (∑ i ∈ a, M i) := by
  intro u hu
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi u hu)

theorem Local.past (ha : F.Local s A) (h : s ≤ t) (hv : F.Past t v) :
    F.Past t (A *ᵥ v) := by
  unfold Past at *
  rw [Matrix.mulVec_mulVec,← ha t h,← Matrix.mulVec_mulVec,hv]

theorem Local.future (ha : F.Local s A) (h : s ≤ t) (hv : F.Future t v) :
    F.Future t (A *ᵥ v) := by
  unfold Future at *
  rw [Matrix.mulVec_mulVec,← ha t h,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

theorem Local.last (ha : F.Local s A) (h : s ≤ t) (hv : F.Last t v) :
    F.Last t (A *ᵥ v) :=
  ⟨ha.past (Nat.le_succ_of_le h) hv.next,ha.future h hv.zero⟩

theorem Local.extend (ha : F.Local s A) (hv : F.Past s v) (hw : F.Future s w) :
    weight (A *ᵥ v) ≤ weight (A *ᵥ (v+w)) := by
  rw [Matrix.mulVec_add,weight_add_orthogonal
    ((ha.past le_rfl hv).orthogonal (ha.future le_rfl hw))]
  exact le_add_of_nonneg_right (weight_nonneg _)

theorem Blind.touch (ha : F.Blind t A) (hv : F.Past t v) : F.Future t (A *ᵥ v) := by
  change F.cut t * A * F.cut t = 0 at ha
  change F.cut t *ᵥ v = v at hv
  change F.cut t *ᵥ (A *ᵥ v) = 0
  rw [Matrix.mulVec_mulVec]
  calc
    _ = (F.cut t * A) *ᵥ (F.cut t *ᵥ v) := by rw [hv]
    _ = 0 := by rw [Matrix.mulVec_mulVec,ha,Matrix.zero_mulVec]

theorem Blind.star (ha : F.Blind t A) : F.Blind t Aᴴ := by
  unfold Blind at *
  simpa only [Matrix.conjTranspose_mul,F.self,Matrix.conjTranspose_zero,Matrix.mul_assoc]
    using congrArg Matrix.conjTranspose ha

structure Mark (F : Filtration X) (t : ℕ) (A : CMatrix X) : Prop where
  after : F.Local (t+1) A
  blind : F.Blind t A

theorem Mark.star (ha : F.Mark t A) : F.Mark t Aᴴ := ⟨ha.after.star,ha.blind.star⟩

theorem Mark.new (ha : F.Mark t A) (hv : F.Past t v) : F.Last t (A *ᵥ v) :=
  ⟨ha.after.past le_rfl (hv.mono (Nat.le_succ t)),ha.blind.touch hv⟩

theorem Mark.old (ha : F.Mark t A) (h : t < s) (hv : F.Last s v) :
    F.Last s (A *ᵥ v) := ha.after.last h hv

theorem Mark.two (ha : F.Mark t A) (hv : F.Last s v) (h : s ≠ t) :
    F.Last (max s t) (A *ᵥ v) := by
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [max_eq_right hl.le]
    exact ha.new (hv.next.mono hl)
  · rw [max_eq_left hl.le]
    exact ha.old hl hv

end Filtration

end QuantumSwitch.Accuracy.Optimal.Precision
