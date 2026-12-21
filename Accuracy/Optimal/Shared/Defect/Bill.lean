import Accuracy.Optimal.Shared.Defect.Strip

/-! # Summing the Y indices at the coincident time -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Defect
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open BPrice

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)
variable (i j r y z : Fin k)

theorem charge_pull :
    (∑ j, ∑ r, (S.deltaB C a F c e s (i,j))ᴴ * tab S C a e s (y,j) (z,r) *
      S.deltaB C a F c e s (i,r)) =
      ∑ n, total S C a s n • V S C a e s F n y z := by
  simp only [dark_gram,real_scalar,← charge_total,Finset.sum_smul]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem dark_grid (v : Fin k → S.Evidence C a → ℂ) :
    grid (tab S C a e s)
        (fun p => S.deltaB C a F c e s (i,p.2) *ᵥ v p.1) =
      ∑ n, total S C a s n * testLine (V S C a e s F n) v := by
  have he (n : (S.staged C a).tapes.mid s) :
      total S C a s n * testLine (V S C a e s F n) v =
        testLine (fun y z => total S C a s n • V S C a e s F n y z) v :=
    (testLine_scale _ _ _).symm
  simp only [he]
  rw [← testLine_sum]
  unfold grid testLine
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type,overlap_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← charge_pull S C a c e s F i y z]
  simp only [Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]

theorem dark_grid_bound (v : Fin k → S.Evidence C a → ℂ) :
    grid (tab S C a e s)
        (fun p => S.deltaB C a F c e s (i,p.2) *ᵥ v p.1) ≤
      k/6 * testLine (S.portX C a F e s) v := by
  have he : S.portX C a F e s = fun y z => ∑ n, V S C a e s F n y z :=
    funext fun y => funext fun z => port_sum S C a e s F y z
  rw [dark_grid,he,testLine_sum _ (V S C a e s F),Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_right (total_le S C a s n) (V_nonneg S C a e s F n v)

variable (v : Pair k → S.Evidence C a → ℂ)

def block (l m : Pair k) := S.deltaB C a F c e s m *ᵥ v l

theorem dark_weight :
    weight (∑ l, ∑ m, S.atomB C a c e s l m *ᵥ block S C a c e s F v l m) ≤
      (24 * (k:ℝ)^2) * testPair (S.portX C a F e s) v := by
  apply (row_charge S C a c e s _).trans
  rw [Fintype.sum_prod_type]
  rw [show 24 * (k:ℝ)^2 = 144 * (k * (k/6 : ℝ)) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [testPair,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    dark_grid_bound S C a c e s F i (fun y => v (x,y)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hh
  exact hh

theorem bright_weight :
    weight (∑ l, S.deltaU C a F c e s l *ᵥ v l) =
      (1/2 : ℝ) * testPair (S.portX C a F e s) v := by
  rw [weight_many]
  simp only [Fintype.sum_prod_type,bright_gram,testPair,testLine,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [light,ite_eq_left rfl,Matrix.smul_mulVec,overlap_smul_right]
    rw [show (2:ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) by simp,Complex.re_ofReal_mul]
  intro w _ hw
  simp [light,Ne.symm hw]

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
