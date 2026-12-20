import QuantumSwitch.Gaussian.RotationTest
import QuantumSwitch.Gaussian.ScalarBound

/-! # Uniform scalar tests of all input rotations of the second isometry -/

open Matrix MeasureTheory Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

abbrev TestIndex (K R : Type) [Fintype K] [Fintype R] :=
  Matrix K K ℂ × Vec (K × K) × Vec (R × R)

theorem rotated_tail {W : StiefelArray K R} {B t : ℝ} (ht : 0 ≤ t) (hw : Controlled W B) :
    (standard ((K × R) × K)).real {x | 4 * (t * Real.sqrt B) < ‖testMap W (array x)‖} ≤
      9^(2*Fintype.card K^2 + (2*Fintype.card (K × K) + 2*Fintype.card (R × R))) *
        Real.exp (-t^2) := by
  obtain ⟨s,hs,hsize⟩ := matrix_net K
  obtain ⟨u,hu⟩ := sphere_net (K × K) (by decide : 0 < 4)
  obtain ⟨v,hv⟩ := sphere_net (R × R) (by decide : 0 < 4)
  let bad := fun p : TestIndex K R => {x : Draw K R | t * Real.sqrt B <
    ‖⟪p.2.1,action (productMap W (array x * p.1)) p.2.2⟫_ℂ‖}
  refine le_trans (union_bound (s := s ×ˢ (u ×ˢ v)) bad ?_ (b := Real.exp (-t^2)) ?_) ?_
  · intro x h
    refine not_lt.mpr ((hs.bound (testMap W (array x)) (t := 2 * (t * Real.sqrt B))
      (by positivity) ?_).trans_eq (by ring))
    intro A hA
    exact net_bilinear hu hv (action (productMap W (array x * A))) (by positivity)
      (fun a ha b hb => le_of_not_gt (h (A,a,b)
        (mem_product.mpr ⟨hA,mem_product.mpr ⟨ha,hb⟩⟩)))
  · rintro ⟨A,a,b⟩ hp
    obtain ⟨hA,hab⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    simp only [bad,test_expand]
    exact scalar_bound _ ht (test_length hw (hs.unit _ hA) (hu.unit _ ha) (hv.unit _ hb))
  have hc := Nat.mul_le_mul hsize (Nat.mul_le_mul hu.size hv.size)
  simp only [card_product,pow_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast hc

def cutoff (K R : Type) [Fintype K] [Fintype R] : ℝ :=
  4 * (Real.sqrt (25 * (Fintype.card K:ℝ)^2) * Real.sqrt (1600 / Fintype.card R))

theorem test_tail_fixed {W : StiefelArray K R} (hw : Controlled W (1600/Fintype.card R))
    (hk : Fintype.card R ≤ Fintype.card K) :
    (standard ((K × R) × K)).real {x | cutoff K R < ‖testMap W (array x)‖} ≤
      Real.exp (-(Fintype.card K:ℝ)) := by
  have h := rotated_tail (Real.sqrt_nonneg (25 * (Fintype.card K:ℝ)^2)) hw
  rw [Real.sq_sqrt (by positivity)] at h
  have hh : (Fintype.card R:ℝ) ≤ Fintype.card K := by exact_mod_cast hk
  refine h.trans ((rate_nets ?_).trans ?_)
  · rw [Fintype.card_prod,Fintype.card_prod]
    push_cast
    nlinarith
  rw [Real.exp_le_exp]
  exact neg_le_neg (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card K))

end QuantumSwitch.Gaussian
