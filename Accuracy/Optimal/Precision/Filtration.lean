import Accuracy.Optimal.Precision.ArchiveStep

/-!
# Chronological orthogonality on the full output

The subspace at time t consists of all vectors with arbitrary prefix
and the ordinary suffix beginning at t. A last change at t lies in the
next space and has zero projection on the preceding one.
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

structure Filtration (X : Type) [Fintype X] where
  cut : ℕ → CMatrix X
  self : ∀ t, (cut t)ᴴ = cut t
  nest : ∀ s t, s ≤ t → cut t * cut s = cut s

namespace Filtration

variable {X : Type} [Fintype X] (F : Filtration X)

def Past (t : ℕ) (v : X → ℂ) : Prop := F.cut t *ᵥ v = v
def Future (t : ℕ) (v : X → ℂ) : Prop := F.cut t *ᵥ v = 0

structure Last (t : ℕ) (v : X → ℂ) : Prop where
  next : F.Past (t+1) v
  zero : F.Future t v

def Local (t : ℕ) (A : CMatrix X) : Prop := ∀ u, t ≤ u → A * F.cut u = F.cut u * A

def Blind (t : ℕ) (A : CMatrix X) : Prop :=
  F.cut t * A * F.cut t = 0

variable {F} {s t : ℕ} {v w : X → ℂ} {A : CMatrix X}

theorem earlier (F : Filtration X) (h : s ≤ t) : F.cut s * F.cut t = F.cut s := by
  simpa [Matrix.conjTranspose_mul,F.self] using congrArg Matrix.conjTranspose (F.nest s t h)

theorem Past.mono (hv : F.Past s v) (h : s ≤ t) : F.Past t v := by
  unfold Past at *
  calc
    _ = F.cut t *ᵥ (F.cut s *ᵥ v) := by rw [hv]
    _ = v := by rw [Matrix.mulVec_mulVec,F.nest s t h,hv]

theorem Future.mono (hv : F.Future t v) (h : s ≤ t) : F.Future s v := by
  unfold Future at *
  rw [← F.earlier h,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

theorem Past.zero (F : Filtration X) (s : ℕ) : F.Past s 0 := Matrix.mulVec_zero _
theorem Future.zero (F : Filtration X) (s : ℕ) : F.Future s 0 := Matrix.mulVec_zero _
theorem Last.trivial (F : Filtration X) (s : ℕ) : F.Last s 0 :=
  ⟨Past.zero F _,Future.zero F _⟩

theorem Past.add (hv : F.Past s v) (hw : F.Past s w) : F.Past s (v+w) := by
  unfold Past at *
  rw [Matrix.mulVec_add,hv,hw]

theorem Future.add (hv : F.Future s v) (hw : F.Future s w) : F.Future s (v+w) := by
  unfold Future at *
  rw [Matrix.mulVec_add,hv,hw,add_zero]

theorem Last.add (hv : F.Last s v) (hw : F.Last s w) : F.Last s (v+w) :=
  ⟨hv.next.add hw.next,hv.zero.add hw.zero⟩

theorem Past.scale (hv : F.Past s v) (z : ℂ) : F.Past s (z • v) := by
  unfold Past at *
  rw [Matrix.mulVec_smul,hv]

theorem Future.scale (hv : F.Future s v) (z : ℂ) : F.Future s (z • v) := by
  unfold Future at *
  rw [Matrix.mulVec_smul,hv,smul_zero]

theorem Last.scale (hv : F.Last s v) (z : ℂ) : F.Last s (z • v) :=
  ⟨hv.next.scale z,hv.zero.scale z⟩

theorem Last.sub (hv : F.Last s v) (hw : F.Last s w) : F.Last s (v-w) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ w]
  exact hv.add (hw.scale _)

variable {I : Type}

theorem Past.sum (a : Finset I) {f : I → X → ℂ} (h : ∀ i ∈ a, F.Past s (f i)) :
    F.Past s (∑ i ∈ a, f i) := by
  unfold Past at *
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl h

theorem Future.sum (a : Finset I) {f : I → X → ℂ} (h : ∀ i ∈ a, F.Future s (f i)) :
    F.Future s (∑ i ∈ a, f i) := by
  unfold Future at *
  rw [Matrix.mulVec_sum]
  exact Finset.sum_eq_zero h

theorem Last.sum (a : Finset I) {f : I → X → ℂ} (h : ∀ i ∈ a, F.Last s (f i)) :
    F.Last s (∑ i ∈ a, f i) :=
  ⟨Past.sum a (fun i hi => (h i hi).next),Future.sum a (fun i hi => (h i hi).zero)⟩

theorem Past.orthogonal (hv : F.Past s v) (hw : F.Future s w) : overlap v w = 0 := by
  have hh := adjoint_pair (F.cut s) v w
  unfold Past at hv
  unfold Future at hw
  simpa [hw,F.self,hv,overlap] using hh.symm

theorem Last.separate (hv : F.Last s v) (hw : F.Last t w) (h : s ≠ t) :
    overlap v w = 0 := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact (hv.next.mono hl).orthogonal hw.zero
  · rw [overlap_flip,(hw.next.mono hl).orthogonal hv.zero,map_zero]

theorem Last.sum_weight (a : Finset I) {f : I → X → ℂ} (r : I → ℕ)
    (hr : Injective r) (h : ∀ i ∈ a, F.Last (r i) (f i)) :
    weight (∑ i ∈ a, f i) = ∑ i ∈ a, weight (f i) :=
  weight_sum a f fun i hi j hj hn => (h i hi).separate (h j hj) (fun e => hn (hr e))

end Filtration

end QuantumSwitch.Accuracy.Optimal.Precision
