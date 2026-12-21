import Accuracy.Optimal.Sectors.Height
import Accuracy.Optimal.Sectors.Reduce

/-! # A commuting family of six self-adjoint observables -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open scoped Classical

inductive Observable
  | count
  | row
  | block (s : Bool) (a b : Bit) (different : a ≠ b)

def Observable.cut (r : ℝ) : Observable → Cutoff
  | .count => .count r
  | .row => .row ⌊r⌋₊
  | .block s a b h => .block s a b h r

variable (u : Axes k) (L : Layers) (n : ℕ) (X : Register)

def measure : Observable → CMatrix (X × Cloud L k n)
  | .count => number u L n X
  | .row => firstRow L k n X
  | .block s a b _ => quadratic (mix u L n) X s a b

theorem measure_self (p : Observable) : (measure u L n X p).IsHermitian := by
  cases p with
  | count =>
    show (liftOp X (occupation ((mix u L n).side false)))ᴴ = _
    rw [lift_adj,(count_self _).eq]
    rfl
  | row => exact firstRow_self _ _ _ _
  | block s a b _ => exact (square_lift _ _ _ _).isHermitian

theorem shape_frame (μ : YoungDiagram) (x y : Data k) :
    Commute (L.diag (part L k μ)) ((L.rep (Data k)).unit x y) := by
  change Commute (L.diag (part L k μ)) (L.gen (Matrix.single x y 1))
  unfold Commute SemiconjBy Layers.gen
  rw [L.diag_mul,L.diag_mul]
  refine congrArg L.diag (funext fun i => ?_)
  unfold part
  split
  · exact Young.schur_natural _ (fun g => (wires_collective g _).eq) _
  rw [Matrix.zero_mul,Matrix.mul_zero]

theorem count_height :
    Commute (number u L n X) (firstRow L k n X) := by
  unfold firstRow
  refine Commute.sum_right _ _ _ fun μ _ => ?_
  have hh : Commute (number u L n X) (shape L k n X μ) :=
    lift_commute (separated (L.diag (part L k μ)) (occupation (u.rep n))).symm X
  unfold Commute SemiconjBy
  rw [Matrix.mul_smul,Matrix.smul_mul,hh.eq]

theorem height_quadratic (s : Bool) (a b : Bit) :
    Commute (firstRow L k n X) (quadratic (mix u L n) X s a b) := by
  have hh (μ : YoungDiagram) : Commute (shape L k n X μ)
      (quadratic (mix u L n) X s a b) := by
    apply lift_commute
    apply square_commute
    intro i j
    cases s
    · exact separated _ ((u.rep n).unit i j)
    let B := (1 : CMatrix (Tape k n))
    change Commute (L.diag (part L k μ) ⊗ₖ B) (((L.rep (Data k)).unit i j) ⊗ₖ B)
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(shape_frame L μ i j).eq]
  unfold firstRow
  refine Commute.sum_left _ _ _ fun μ _ => ?_
  unfold Commute SemiconjBy
  rw [Matrix.smul_mul,Matrix.mul_smul,(hh μ).eq]

theorem measure_commute (p r : Observable) :
    Commute (measure u L n X p) (measure u L n X r) := by
  cases p <;> cases r <;> simp only [measure]
  · exact Commute.refl _
  · exact count_height _ _ _ _
  · exact number_square _ _ _ _ _ _ _
  · exact (count_height _ _ _ _).symm
  · exact Commute.refl _
  · exact height_quadratic _ _ _ _ _ _ _
  · exact (number_square _ _ _ _ _ _ _).symm
  · exact (height_quadratic _ _ _ _ _ _ _).symm
  apply quadratic_commute <;> assumption

theorem measure_high (p : Observable) (ht : 0 ≤ t) :
    high (measure u L n X p) t = project u L n X (p.cut t) := by
  cases p with
  | row => exact high_firstRow L k n X ht
  | count | block => rfl

theorem high_pair (p r : Observable) (b c : ℝ) :
    Commute (high (measure u L n X p) b) (high (measure u L n X r) c) :=
  high_commute (measure_commute _ _ _ _ _ _) _ _

end QuantumSwitch.Accuracy.Optimal.Sectors
