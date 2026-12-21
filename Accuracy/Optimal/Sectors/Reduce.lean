import Accuracy.Optimal.Sectors.Commute

/-! # Compatibility with the isometric Haar realization -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable [NeZero k] (a : L.Rows (Data k))

/-- The positive square root of the Haar Gram matrix, in the same
order as the three factors of the incident coefficient vector. -/
def root (n : ℕ) (X : Register) : CMatrix (X × Cloud L k n) :=
  onFrame X n (Layers.embed a)

def raw (M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ) : Packed L k n X :=
  fun x => M x.2.1 (x.2.2,x.1)

theorem coeff_raw (M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ) :
    coeff a M = root a n X *ᵥ raw M := by
  funext ⟨x,r,s⟩
  simp [root,raw,coeff,shuffle,Layers.pack,onFrame,liftOp,Matrix.mulVec,dotProduct,
    Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    Finset.sum_ite_irrel]

theorem embed_row (r : ℕ) : Commute (Layers.embed a) (oversized L k r) := by
  have h := Layers.gram_commute a (fun s => 1 - Young.rowCut (Data k) s r)
    (fun x y => orbitGram_commute x y _
      (fun g => (Commute.one_right _).sub_right (Young.rowCut_perm _ _ _ g).symm))
  exact h.cfcₙ_nnreal NNReal.sqrt

theorem root_number (u : Axes k) (n : ℕ) (X : Register) :
    Commute (root a n X) (number u L n X) :=
  lift_commute (separated (Layers.embed a) (occupation (u.rep n))) _

theorem root_row (n : ℕ) (X : Register) (r : ℕ) :
    Commute (root a n X) (rowAbove L k n r X) := by
  apply lift_commute
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(embed_row a r).eq]

theorem root_square (u : Axes k) (n : ℕ) (X : Register) (s : Bool) (i j : Bit) :
    Commute (root a n X) (quadratic (mix u L n) X s i j) := by
  apply lift_commute
  apply square_commute
  intro x y
  cases s
  · exact separated _ ((u.rep n).unit x y)
  let B := (1 : CMatrix (Tape k n))
  change Commute (Layers.embed a ⊗ₖ B) (L.gen (Matrix.single x y 1) ⊗ₖ B)
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(Layers.embed_gen a _).eq]

theorem root_project (u : Axes k) (n : ℕ) (X : Register) (p : Cutoff) :
    Commute (root a n X) (project u L n X p) := by
  cases p with
  | count r => exact ((root_number a u n X).symm.cfc_real _).symm
  | row r => exact root_row a n X r
  | block s i j _ r => exact ((root_square a u n X s i j).symm.cfc_real _).symm

variable {a} {f : FrameFn k n X} {v : Packed L k n X}

/-- The projected vector has a holomorphic representative in the
original Haar space. In particular no tail outside this space is used. -/
theorem project_tracks (h : Tracks a f v) (u : Axes k) (p : Cutoff) :
    ∃ g : FrameFn k n X, Tracks a g (project u L n X p *ᵥ v) := by
  obtain ⟨M,rfl,rfl⟩ := h
  let r := project u L n X p *ᵥ raw M
  let D := Matrix.of fun i (o : Tape k n × X) => r (o.2,i,o.1)
  refine ⟨Layers.onFrame a D,D,rfl,?_⟩
  rw [coeff_raw,coeff_raw,Matrix.mulVec_mulVec,← (root_project a u n X p).eq,
    ← Matrix.mulVec_mulVec]
  rfl

end QuantumSwitch.Accuracy.Optimal.Sectors
