import Paper.Lower.Flags.Observable

/-!
# The normalized coherent Bell input and its two ordered Kraus outputs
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

open QuantumSwitch.Haar (order0 order1 factor order0_apply order1_apply StiefelArray)

def probe (K : Type) [Fintype K] [DecidableEq K] (x : K × Fin 2 × K) : ℂ :=
  if x.1 = x.2.2 then β (Fin 2) * β K else 0

def coeff (R : Type) [Fintype R] : ℂ := β (Fin 2) * (Fintype.card R : ℂ)⁻¹

theorem coeff_factor (K R : Type) [Fintype K] [Fintype R] [Nonempty R] :
    coeff R * factor K R = β (Fin 2) * β K := by
  have hr : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [coeff,factor,div_eq_mul_inv,← mul_assoc,mul_assoc (β (Fin 2)),
    inv_mul_cancel₀ hr,mul_one]
  rfl

theorem coeff_square (R : Type) [Fintype R] :
    conj (coeff R) * coeff R = (2:ℂ)⁻¹ * ((Fintype.card R : ℂ)^2)⁻¹ := by
  have hc : conj (coeff R) = coeff R := by simp [coeff,β]
  rw [hc,← sq,coeff,mul_pow,β_square,inv_pow,Fintype.card_fin]
  norm_num

theorem probe_weight (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    weight (probe K) = 1 := by
  simp [weight,probe,Fintype.sum_prod_type,apply_ite,mul_pow,β_weight]

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [Nonempty R]
  (W V : StiefelArray K R)

theorem probe_pick0 (i j : R) :
    pick (wave (switchOp (block W i) (block V j)) (probe K)) 0 =
      coeff R • fun p => order0 W V p (i,j) := by
  funext ⟨a,b⟩
  change _ = coeff R * order0 W V (a,b) (i,j)
  rw [order0_apply,← mul_assoc,coeff_factor]
  simp [wave,pick,probe,Fintype.sum_prod_type,ite_mul,
    Pattern.block,Matrix.mul_apply]

theorem probe_pick1 (i j : R) :
    pick (wave (switchOp (block W i) (block V j)) (probe K)) 1 =
      coeff R • fun p => order1 W V p (i,j) := by
  funext ⟨a,b⟩
  change _ = coeff R * order1 W V (a,b) (i,j)
  rw [order1_apply,← mul_assoc,coeff_factor]
  simp [wave,pick,probe,Fintype.sum_prod_type,ite_mul,
    Pattern.block,Matrix.mul_apply]

end

end QuantumSwitch.Paper.Lower.Flags
