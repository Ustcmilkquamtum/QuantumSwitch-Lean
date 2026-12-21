import Accuracy.Optimal.Moments.Charge
import Accuracy.Optimal.Moments.OrderBudget

/-! # Two norm penalties, with the first-row tail charged separately -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def mainBill (ξ : Packed L k q X) (A B : ℝ) (p : Panel k (width A (load q k))) (x : Sample k) :=
  (2*(cutoff A+B)) * ((q:ℝ)^2 * readWeight ξ x +
    (q:ℝ)*(p.cover (guardRate A*k*1) x * readWeight ξ x))

def discardedBill (ξ : Packed L k q X) (A : ℝ) (p : Panel k (width A (load q k))) (m : ℕ)
    (x : Sample k) :=
  levelPrice k q m * (p.cover (guardRate A*k*load q k) x * readWeight ξ x)

def baseCost (A B : ℝ) := 2*(cutoff A + B)*(1+coverPrice A)

variable {ξ : Packed L k q X} {R : CMatrix (Tape k q)}

theorem VisibleFit.ordinary (ha : 1 ≤ A) (hb : 0 ≤ B) (hl : 1 ≤ load q k)
    (p : Panel k (width A (load q k))) (h : VisibleFit (width A (load q k))
      (Real.exp (exponent A*k)) ξ) :
    Charge (mainBill ξ A B p) (baseCost A B*(q:ℝ)^2) := by
  have hu := zero_lt_one.trans_le (cutoff_ge ha)
  have hw : weight ξ ≤ 1 := by simpa using mag_square_le _ h.start
  have hc := h.charge ha hl p (le_refl (1:ℝ)) (d := 0) (by positivity) (by simpa)
  have hh := ((Charge.total ξ hw).times (sq_nonneg (q:ℝ))).add (hc.times (Nat.cast_nonneg q))
  apply (hh.times (show 0 ≤ 2*(cutoff A+B) by positivity)).pay
  rw [neg_zero,Real.exp_zero,baseCost]
  exact le_of_eq (by ring)

omit [NeZero k] in
theorem past_bound (hr : Rᴴ = R) (hs : R*R = R) : Bound 1 (1-R) := by
  apply Bound.projection
  · rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hr]
  rw [sub_mul,mul_sub R,mul_one,hs,one_mul,sub_self,sub_zero]

theorem VisibleFit.discarded (ha : 1 ≤ A) (hl : SufficientLoad k q)
    (p : Panel k (width A (load q k))) (h : VisibleFit (width A (load q k))
      (Real.exp (exponent A*k)) ξ) (hr : Rᴴ = R) (hs : R*R = R)
    (ht : weight (leftover R ξ) ≤ Real.exp (-(k*load q k))) (hm : 7*(m+1)+2 ≤ k) :
    Charge (discardedBill (leftover R ξ) A p m) (6*coverPrice A*(q:ℝ)^2) :=
  (((h.filter (past_bound hr hs)).charge ha hl.1 p hl.1 le_rfl ht).times
    (levelPrice_nn k q m)).pay (level_cost ha hl hm)

end QuantumSwitch.Accuracy.Optimal.Moments
