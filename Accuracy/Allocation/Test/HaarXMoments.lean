import Accuracy.Allocation.Test.HaarXBasic
import QuantumSwitch.Haar.SwapTwirl

/-! # Two-copy moment of one Haar column with arbitrary inserted matrix -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarX
open Score Physical
open QuantumSwitch.Haar.Swap

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (o : I)

theorem single_pair (i j : I) :
    singlePair i j o o = δ i j / (Fintype.card I : ℂ) := by
  unfold singlePair Haar.pairing
  simp_rw [mul_comm (conj _)]
  rw [Cut.first_moment]
  by_cases h : i = j <;> simp [δ,h,Ne.symm,div_eq_mul_inv]

/-- The coefficient formula for (I + SWAP)/(k(k+1)), including k = 1. -/
theorem fourth (i j a b : I) :
    (Fintype.card I : ℂ) * (Fintype.card I + 1) *
      (∫ U, (x o U * (x o U)ᴴ) i j * (x o U * (x o U)ᴴ) a b ∂unitaryHaarMeasure) =
      δ i j * δ a b + δ i b * δ a j := by
  have ht := contracted o o o o j b i a
  rw [delta_self,one_mul,one_mul,single_pair,single_pair] at ht
  have he : (∫ U, (x o U * (x o U)ᴴ) i j * (x o U * (x o U)ᴴ) a b ∂unitaryHaarMeasure) =
      Haar.pairing (mon j b o o) (mon i a o o) := by
    unfold Haar.pairing
    congr 1
    funext U
    simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,
      x,Matrix.of_apply,mon,Complex.star_def,map_mul]
    ring
  rw [he,mul_assoc,add_mul,one_mul]
  rw [ht]
  have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs (i j : I) : δ i j = δ j i := by simp [δ,eq_comm]
  rw [hs j i,hs b a,hs j a,hs b i]
  field_simp

theorem two_integrable (V : CMatrix I) :
    Integrable (fun U => (x o U * (x o U)ᴴ) * V * (x o U * (x o U)ᴴ)) unitaryHaarMeasure :=
  (((projector_continuous o).matrix_mul continuous_const).matrix_mul
    (projector_continuous o)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_two (V : CMatrix I) :
    ((Fintype.card I : ℂ) * (Fintype.card I + 1)) •
      (∫ U, (x o U * (x o U)ᴴ) * V * (x o U * (x o U)ᴴ) ∂unitaryHaarMeasure) =
      V + V.trace • (1 : CMatrix I) := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Yoshida.entry_integral (two_integrable o V)]
  let P := fun U => x o U * (x o U)ᴴ
  let f := fun a b : I => fun U => V a b * (P U i a * P U b j)
  have he (U) : (P U * V * P U) i j = ∑ a, ∑ b, f a b U := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp only [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold f
    ring
  have hf (a b : I) : Integrable (f a b) unitaryHaarMeasure :=
    (Haar.integrable (((projector_continuous o).matrix_elem i a).mul
      ((projector_continuous o).matrix_elem b j))).const_mul (V a b)
  change _ * (∫ U, (P U * V * P U) i j ∂unitaryHaarMeasure) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hf a b))]
  have hh (a b : I) :
      (Fintype.card I : ℂ) * (Fintype.card I + 1) * (∫ U, f a b U ∂unitaryHaarMeasure) =
        V a b * (δ i a * δ b j + δ i j * δ b a) := by
    unfold f P
    rw [integral_const_mul,mul_left_comm,fourth]
  simp only [integral_finsetSum _ (fun b _ => hf _ b),Finset.mul_sum,hh]
  simp [δ,Matrix.trace,Matrix.one_apply,mul_ite,mul_add,Finset.sum_add_distrib]

end QuantumSwitch.Accuracy.Allocation.Test.HaarX
