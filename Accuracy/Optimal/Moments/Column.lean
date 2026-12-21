import Accuracy.Optimal.Moments.Ratios
import Accuracy.Lower.Frame.MatrixBounds

/-!
# Ordered column moments of a tuple of operators

The sum of all squares at length two is obtained by commuting through
once in the square of the column Gram. The commutator is tested only on
the output column. Thus a cutoff on that column suffices.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Lower Lower.Frame
open scoped ComplexConjugate

namespace Column
variable {I X : Type} [Fintype I] [Fintype X] (A : I → CMatrix X)

def mass : ℕ → (X → ℂ) → ℝ
  | 0, v => weight v
  | n+1, v => ∑ i, mass n (A i *ᵥ v)

@[simp] theorem mass_zero (v : X → ℂ) : mass A 0 v = weight v := rfl
theorem mass_succ (n : ℕ) (v : X → ℂ) :
    mass A (n+1) v = ∑ i, mass A n (A i *ᵥ v) := rfl

theorem mass_nonneg (n : ℕ) (v : X → ℂ) : 0 ≤ mass A n v := by
  induction n generalizing v with
  | zero => exact weight_nonneg _
  | succ n ih => exact Finset.sum_nonneg fun _ _ => ih _

def column (v : X → ℂ) : I × X → ℂ := fun x => (A x.1 *ᵥ v) x.2

theorem weight_column (v : X → ℂ) : weight (column A v) = mass A 1 v := by
  rw [weight_prod]
  rfl

def square : CMatrix X := ∑ i, (A i)ᴴ * A i

def kernel : CMatrix (I × X) :=
  Matrix.of fun a b => (A a.1 * (A b.1)ᴴ - (A b.1)ᴴ * A a.1) a.2 b.2

theorem overlap_square (v : X → ℂ) :
    overlap v (square A *ᵥ v) = (mass A 1 v : ℂ) := by
  rw [square,Matrix.sum_mulVec,overlap_sum_right,mass_succ,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mulVec_mulVec,adjoint_pair (A i)ᴴ,Matrix.conjTranspose_conjTranspose,
    overlap_self,mass_zero]

theorem kernel_pair (f : I × X → ℂ) :
    overlap f (kernel A *ᵥ f) =
      ∑ i, ∑ j, overlap (fun x => f (i,x))
        ((A i * (A j)ᴴ - (A j)ᴴ * A i) *ᵥ fun x => f (j,x)) := by
  simp only [overlap, Matrix.mulVec,dotProduct,kernel,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem square_norm (v : X → ℂ) (hc : ∀ i j, Commute (A i) (A j)) :
    (weight (square A *ᵥ v) : ℂ) =
      overlap (column A v) (kernel A *ᵥ column A v) + mass A 2 v := by
  rw [← overlap_self,kernel_pair,square,Matrix.sum_mulVec,overlap_sum_left,
    show (2:ℕ) = 1 + 1 from rfl, mass_succ A 1,Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [overlap_sum_right,mass_succ,Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [column,Matrix.sub_mulVec,overlap_sub_right,mass_zero]
  have h₁ : overlap (((A i)ᴴ * A i) *ᵥ v) (((A j)ᴴ * A j) *ᵥ v) =
      overlap (A i *ᵥ v) ((A i * (A j)ᴴ) *ᵥ A j *ᵥ v) := by
    simp only [← Matrix.mulVec_mulVec]
    exact (adjoint_pair _ _ _).symm
  have h₂ : overlap (A i *ᵥ v) (((A j)ᴴ * A i) *ᵥ A j *ᵥ v) =
      (weight (A j *ᵥ A i *ᵥ v) : ℂ) := by
    rw [← Matrix.mulVec_mulVec,adjoint_pair (A j)ᴴ,Matrix.conjTranspose_conjTranspose,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(hc i j).eq,← Matrix.mulVec_mulVec,overlap_self]
  rw [h₁,h₂, sub_add_cancel]

theorem first_defect (v : X → ℂ) (hc : ∀ i j, Commute (A i) (A j)) {d : ℝ}
    (hb : (overlap (column A v) (kernel A *ᵥ column A v)).re ≤ d * weight (column A v)) :
    Defect d (mass A 0 v) (mass A 1 v) (mass A 2 v) := by
  have h := overlap_sq v (square A *ᵥ v)
  rw [overlap_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _ _)] at h
  have hs := congrArg Complex.re (square_norm A v hc)
  rw [Complex.ofReal_re,Complex.add_re,Complex.ofReal_re] at hs
  rw [weight_column] at hb
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hs,hb]) (weight_nonneg _))

theorem iterated_defect {d : ℝ} (hd : 0 ≤ d) (hc : ∀ i j, Commute (A i) (A j))
    (good : ℕ → (X → ℂ) → Prop) {m : ℕ}
    (hstep : ∀ t < m, ∀ v, good t v → ∀ i, good (t+1) (A i *ᵥ v))
    (hb : ∀ t < m, ∀ v, good t v →
      (overlap (column A v) (kernel A *ᵥ column A v)).re ≤ d * weight (column A v)) :
    ∀ r t, t+r < m → ∀ v, good t v →
      Defect d (mass A r v) (mass A (r+1) v) (mass A (r+2) v) := by
  intro r
  induction r with
  | zero =>
    intro t ht v hv
    exact first_defect A v hc (hb t ht v hv)
  | succ r ih =>
    intro t ht v hv
    rw [mass_succ A (r+2),mass_succ A (r+1),mass_succ A r]
    exact Defect.sum hd (fun _ => mass_nonneg _ _ _) (fun _ => mass_nonneg _ _ _)
      (fun _ => mass_nonneg _ _ _) fun i _ =>
        ih (t+1) (by omega) _ (hstep t (by omega) v hv i)

theorem first_le {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hc : ∀ i j, Commute (A i) (A j)) (good : ℕ → (X → ℂ) → Prop) {m : ℕ}
    (hstep : ∀ t < m, ∀ v, good t v → ∀ i, good (t+1) (A i *ᵥ v))
    (hb : ∀ t < m, ∀ v, good t v →
      (overlap (column A v) (kernel A *ᵥ column A v)).re ≤ d * weight (column A v))
    (v : X → ℂ) (hv : good 0 v) :
    mass A 1 v ≤ (r + m*d)*weight v + mass A (m+1) v/r^m :=
  moment_linear (a := fun n => mass A n v) hd hr (fun n => mass_nonneg A n v)
    (fun i hi => iterated_defect A hd hc good hstep hb i 0 (by omega) v hv)

end Column
end QuantumSwitch.Accuracy.Optimal.Moments
