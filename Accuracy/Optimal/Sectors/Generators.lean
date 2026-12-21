import Accuracy.Optimal.Sectors.Observable

/-! # The generators of the actual field in Haar coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable (u : Axes k)

/-- One differential generator on the full vector or one collective
matrix unit on all of the selected releases. -/
def applyLetter (s : Bool) (i j : Data k) (f : FrameFn k n X) : FrameFn k n X :=
  if s then derivative i j f else recordAction (collectiveOp n (u.unitOp i j)) f

def applySquare (s : Bool) (a b : Bit) (f : FrameFn k n X) : FrameFn k n X :=
  ∑ i, ∑ j, applyLetter u s (b,j) (a,i) (applyLetter u s (a,i) (b,j) f)

variable [NeZero k] {a : L.Rows (Data k)} {f : FrameFn k n X} {v : Packed L k n X}

theorem letter_tracks (s : Bool) (i j : Data k) (h : Tracks a f v) :
    Tracks a (applyLetter u s i j f)
      (liftOp X (((mix u L n).side s).unit i j) *ᵥ v) := by
  cases s
  · exact h.records (collectiveOp n (u.unitOp i j))
  exact h.deriv i j

theorem square_tracks (s : Bool) (c e : Bit) (h : Tracks a f v) :
    Tracks a (applySquare u s c e f) (quadratic (mix u L n) X s c e *ᵥ v) := by
  simp only [quadratic,square,WordAct.unit_adj,lift_sum,lift_mul,Matrix.sum_mulVec,
    ← Matrix.mulVec_mulVec]
  exact Tracks.sum _ fun i => Tracks.sum _ fun j =>
    letter_tracks u s (e,j) (c,i) (letter_tracks u s (c,i) (e,j) h)

theorem number_tracks (h : Tracks a f v) :
    Tracks a (recordAction (collectiveOp n u.select) f) (number u L n X *ᵥ v) :=
  h.records (collectiveOp n u.select)

theorem number_mgf (h : Tracks a f v) (r : ℝ) :
    energy (cfc (fun x : ℝ => Real.exp (r*x)) (number u L n X)) v =
      sizeField (recordAction (u.shade n (r/2)) f) := by
  rw [number_mean u h]
  have he : (u.shade n (r/2) ⊗ₖ (1 : CMatrix X))ᴴ *
      (u.shade n (r/2) ⊗ₖ (1 : CMatrix X)) = u.shade n r ⊗ₖ (1 : CMatrix X) := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,u.shade_adj,u.shade_add,
      add_halves,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← he]
  simp only [energy_gram]
  rfl

/-- Actual Haar squared norm of the holomorphic tail. -/
theorem high_size (p : Observable) (ht : 0 ≤ t) (h : Tracks a f v) :
    ∃ g : FrameFn k n X, Tracks a g (high (measure u L n X p) t *ᵥ v) ∧
      sizeField g = weight (high (measure u L n X p) t *ᵥ v) := by
  rw [measure_high u L n X p ht]
  obtain ⟨g,hg⟩ := project_tracks h u (p.cut t)
  exact ⟨g,hg,hg.size⟩

end QuantumSwitch.Accuracy.Optimal.Sectors
