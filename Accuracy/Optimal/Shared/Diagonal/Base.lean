import Accuracy.Optimal.Shared.Diagonal.Cap
import Accuracy.Optimal.Precision.ALocal

/-! # The canonical component of the coincident transfer -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (s : Fin q) (x y : Fin k)
  {P Q V W : CMatrix (Tape k q)} {H : ℝ}

def base := S.diagonalA C a F c e (S.state C a F p) s (0,y)

theorem J_atom (m : Pair k) :
    J S C a c s x * S.atomA C a c e s (0,y) m = S.atomA C a c e s (x,y) m := by
  simp only [J,Setting.atomA,Setting.markA_piece,Matrix.mul_smul,Setting.piece_mul,
    col_mul,ite_true,Matrix.one_mul]

theorem J_base : J S C a c s x *ᵥ base S C a F c e p s y =
    S.diagonalA C a F c e (S.state C a F p) s (x,y) := by
  simp only [base,Setting.diagonalA,Matrix.mulVec_smul,Matrix.mulVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [Matrix.mulVec_mulVec,J_atom]

theorem uniform :
    weight (S.diagonalA C a F c e (S.state C a F p) s (x,y)) =
      weight (base S C a F c e p s y) := by
  have he : J S C a c s 0 *ᵥ base S C a F c e p s y =
      base S C a F c e p s y := J_base S C a F c e p s 0 y
  have h : (J S C a c s x)ᴴ * J S C a c s x = J S C a c s 0 := by
    simp only [J,Setting.piece_adj,Setting.piece_mul,Matrix.conjTranspose_one,col_adj,col_mul,
      ite_true,Matrix.one_mul]
  rw [← J_base,weight_form,h,testReal,he,weight_real]

def price (K : ℕ) (B : ℝ) := 2*‖fee K B‖^2*tagCost K

theorem price_nn (K : ℕ) (B : ℝ) : 0 ≤ price K B :=
  mul_nonneg (by positivity) (tagCost_nn K)

theorem base_budget :
    (∑ y, weight (base S C a F c e p s y)) ≤ price K S.B := by
  let v (m : Pair k) := S.deltaFirst C a F c e s m *ᵥ S.state C a F p
  have hd : (∑ m, weight (v m)) ≤ tagCost K*k := by
    simpa only [Setting.state_mass,mul_one] using (S.normFirst C a F c e s).free (S.state C a F p)
  have he : testPair (S.Aline C a 1 s) v ≤ 2*k*(tagCost K*k) := by
    rw [Setting.panel_A,testPair]
    refine (Finset.sum_le_sum (fun x _ => S.panel_small C a s true 1 (fun y => v (x,y)))).trans ?_
    rw [← Finset.mul_sum]
    rw [Fintype.sum_prod_type] at hd
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have ht := (S.atomA_row C a c e s v).trans (mul_le_mul_of_nonneg_left he (by positivity))
  change (∑ l, weight (S.diagonalA C a F c e (S.state C a F p) s l)) ≤ _ at ht
  rw [Fintype.sum_prod_type] at ht
  simp only [uniform,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  exact (mul_le_mul_iff_right₀ hk).mp (ht.trans_eq (by unfold price; field_simp))

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
