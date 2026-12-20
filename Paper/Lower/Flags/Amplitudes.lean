import Paper.Lower.Flags.Observable
import QuantumSwitch.Haar.TwoOrders
import Paper.Lower.Pattern.Insert

/-!
# Physical contractions and the exact mixed-derivative residual
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open scoped Matrix.Norms.L2Operator
open QuantumSwitch.Haar (order0 order1 factor factor_conj order0_apply order1_apply
  Coeffs amplitude0 amplitude1 defect0 defect1 StiefelArray)

variable {K R I : Type} [Fintype K] [Fintype R]
  (P : I → Coeffs K R) (W V : StiefelArray K R)

def v0 (o : I) (i j : R) : ℂ :=
  factor K R * amplitude0 (P o) W V i j

theorem v0_entry (o : I) (i j : R) :
    v0 P W V o i j = ((order0 W V)ᴴ *ᵥ Haar.ket W V (P o)) (i,j) := by
  simp only [v0,amplitude0,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    order0_apply,Complex.star_def,map_mul,factor_conj,map_sum,Haar.ket,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem v0_energy [Fintype I] [DecidableEq R] [DecidableEq K]
    (hb : ∑ o, ∑ a, ∑ b, ‖bvalue W V (P o a b)‖^2 ≤ 1) :
    ∑ o, ∑ i, ∑ j, ‖v0 P W V o i j‖^2 ≤ ‖order0 W V‖^2 := by
  have h : ∑ o, weight (Haar.ket W V (P o)) ≤ 1 := by
    simpa only [weight,Haar.ket,Fintype.sum_prod_type] using hb
  have hh := Finset.sum_le_sum (s := Finset.univ) fun o _ =>
    ((Bound.of_norm (order0 W V)).adjoint (sq_nonneg _)) (Haar.ket W V (P o))
  rw [← Finset.mul_sum] at hh
  have hr := hh.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  simpa only [v0_entry,weight,Fintype.sum_prod_type,mul_one] using hr

def v1 (o : I) (i j : R) : ℂ :=
  factor K R * amplitude1 (P o) W V i j

theorem v1_entry (o : I) (i j : R) :
    v1 P W V o i j = ((order1 W V)ᴴ *ᵥ Haar.ket W V (P o)) (i,j) := by
  simp only [v1,amplitude1,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    order1_apply,Complex.star_def,map_mul,factor_conj,map_sum,Haar.ket,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem v1_energy [Fintype I] [DecidableEq R] [DecidableEq K]
    (hb : ∑ o, ∑ a, ∑ b, ‖bvalue W V (P o a b)‖^2 ≤ 1) :
    ∑ o, ∑ i, ∑ j, ‖v1 P W V o i j‖^2 ≤ ‖order1 W V‖^2 := by
  have h : ∑ o, weight (Haar.ket W V (P o)) ≤ 1 := by
    simpa only [weight,Haar.ket,Fintype.sum_prod_type] using hb
  have hh := Finset.sum_le_sum (s := Finset.univ) fun o _ =>
    ((Bound.of_norm (order1 W V)).adjoint (sq_nonneg _)) (Haar.ket W V (P o))
  rw [← Finset.mul_sum] at hh
  have hr := hh.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  simpa only [v1_entry,weight,Fintype.sum_prod_type,mul_one] using hr

variable {T : Register}

theorem v0_sub (P : I → Coeffs T R) (W V : StiefelArray T R) (o : I) (i j : R) :
    v0 P W V o i j - w0 P W V o i j = factor T R * defect0 (P o) W V i j := by
  simp only [v0,w0,defect0,Haar.opened,Haar.invSquare,Pattern.scale,
    factor,map_sum,sq,mul_sub,mul_assoc]

theorem v1_sub (P : I → Coeffs T R) (W V : StiefelArray T R) (o : I) (i j : R) :
    v1 P W V o i j - w1 P W V o i j = factor T R * defect1 (P o) W V i j := by
  simp only [v1,w1,defect1,Haar.reverseOpen,Haar.invSquare,Pattern.scale,
    factor,map_sum,sq,mul_sub,mul_assoc]

end

end QuantumSwitch.Paper.Lower.Flags
