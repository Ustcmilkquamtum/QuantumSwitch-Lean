import Accuracy.Optimal.Precision.BellPrice.Money
import Accuracy.Optimal.Precision.BellPrice.Whole
import Accuracy.Optimal.Shared.DarkCost

/-!
# Signed Bell rows from the common tape price

The price is fixed throughout the sum over the differentiated B frame.
This allows the dark-pulse estimate to be applied once to the full sum.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

open Double

theorem signed_rows_of_prices {K : ℕ} [NeZero K] {c B : ℝ}
    (_hc : 0 < c) (_hc' : c ≤ 1/2) (_hB : 1 ≤ B) (hp : Double.Prices K c B) :
    SignedRows K c B := by
  obtain ⟨A,hA,dark⟩ := Shared.dark_cost K
  obtain ⟨D,hD,k₀,price_bound⟩ := hp
  refine ⟨premium K B A D,premium_one _ _ hA hD,k₀,?_⟩
  intro k q _ hk hL S hc hB hG C a p I i j hij T
  obtain ⟨P,hP,hm,ht⟩ := price_bound hk hL S hc hB C a p I i j hij
  have hr := root_price hL hD ht
  have hq : 1 ≤ q := by
    by_contra! h
    have h' := one_load hL
    norm_num [show q = 0 by omega,load] at h'
  have h1 : S.charge C a P (S.packet C a p).field ≤ D * (((k:ℝ)+load q k)/k) :=
    (Film.ordinary_cost _ _ (S.input_mass C a p)).trans hr
  have h2 : S.pulseCharge C a p i j P ≤ A*q*k*(D * (((k:ℝ)+load q k)/k)) := by
    have ha := zero_le_one.trans hA
    have hd := dark k q hq C (S.privateSpace C a) (S.capture C a) p S.G S.O
      (Precision.price q k) (price_pos hL) ((price_small hL).trans (by norm_num))
      hG i j hij (liftPrice S C a P) (S.liftPrice_nonneg C a hP)
    exact hd.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  constructor
  · refine (S.whole_uRow C a p I i j T hP hm).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    rw [hB]
    exact ordinary_scalar K B hL hA hD h1
  · refine (S.whole_wRow C a p I i j T hP hm).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    rw [hB]
    exact pulse_scalar K B hL h2


end QuantumSwitch.Accuracy.Optimal.Precision
