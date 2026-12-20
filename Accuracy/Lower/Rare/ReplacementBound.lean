import Accuracy.Lower.Rare.CleanBounds
import Accuracy.Lower.FlagWindow.YWindow

/-!
# The Bell half at a replacement

The captured input has an arbitrary prior state. Summing it out gives
the factor 1/k in the projected Y mass independently of that state.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Noise

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Bound weight_prod weight_scale bell bell_norm_sq)
open scoped Kronecker

variable {k r : ℕ} [NeZero k] (N : Noise k r) (P : Probability) (l : Bit)
    (W : Columns k r) (hw : Wᴴ * W = 1)

def cell (u : Fin k → ℂ) (x : Fin k) : CMatrix (Fin k) :=
  ∑ y, u y • N.operation W (replace,x,y)

theorem cell_vec (u : Fin k → ℂ) (x : Fin k) (w : Fin k → ℂ) :
    N.cell W u x *ᵥ w = ((N.η.root : ℂ) * bell k * w x) • u := by
  funext i
  simp [cell,replace_op,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.single_apply,
    ite_and]
  ring

theorem cell_sum (u : Fin k → ℂ) (hu : weight u ≤ 1) (w : Fin k → ℂ) :
    ∑ x, weight (N.cell W u x *ᵥ w) ≤ (k : ℝ)⁻¹ * weight w := by
  simp only [N.cell_vec,weight_scale,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,N.η.root_sq,bell_norm_sq]
  rw [show weight w = ∑ x, ‖w x‖^2 from rfl,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  exact (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg N.η.nonneg (by positivity)) (sq_nonneg _)) hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) N.η.le_one)
      (sq_nonneg _))

theorem lift_sum (u : Fin k → ℂ) (hu : weight u ≤ 1) (w : Code k → ℂ) :
    ∑ x, weight (((1 : CMatrix Label) ⊗ₖ N.cell W u x) *ᵥ w) ≤
      (k : ℝ)⁻¹ * weight w := by
  have eq (x : Fin k) (z : Label) :
      (fun y => (((1 : CMatrix Label) ⊗ₖ N.cell W u x) *ᵥ w) (z,y)) =
        N.cell W u x *ᵥ (fun y => w (z,y)) := by
    funext y
    simp [Matrix.mulVec,dotProduct,Matrix.one_apply,Fintype.sum_prod_type,ite_mul]
  simp only [weight_prod (Y := Fin k) (X := Label),eq]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => N.cell_sum W u hu (fun y => w (z,y))

theorem replacement :
    FlagWindow.YBound (T := Wire k) replace ((N.branches W hw).kraus P l) P.p := by
  intro u hu v
  have eq (x : Fin k) : (∑ y, u y • (N.branches W hw).kraus P l (replace,x,y)) =
      labelGate P l true ⊗ₖ N.cell W u x :=
    sum_packet P l (fun y => N.operation W (replace,x,y)) u
  simp only [eq,fun x => packet P l (N.cell W u x),← Matrix.mulVec_mulVec,Fintype.card_fin]
  calc
    _ ≤ ∑ x, P.p * weight (((1 : CMatrix Label) ⊗ₖ N.cell W u x) *ᵥ v) :=
      Finset.sum_le_sum fun _ _ => (label_bound P l).tensor_right _
    _ ≤ _ := by
      rw [← Finset.mul_sum,div_eq_mul_inv,mul_assoc]
      exact mul_le_mul_of_nonneg_left (N.lift_sum W u hu v) P.nonneg

end QuantumSwitch.Accuracy.Lower.Rare.Noise
