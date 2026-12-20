import Paper.Lower.Estimate.Regularity

/-!
# Controlling both derivative residuals by the orbit bounds
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

open Haar (OrbitBounds cols_iso)

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] [Nonempty T]
  {n q : ℕ} {C η : ℝ} (L : Plan T R q n) (ι : T ↪ T × R)

namespace Plan

theorem size (s : Mask n) (l : Fin 2) (X : Pairs (T × R)) :
    ∑ o, Haar.sizeAt ι (L.model s l o) X ≤ 1 := by
  simp only [Haar.sizeAt,Haar.ev_apply]
  exact L.bounded s l _ _ (cols_iso ι X.1) (cols_iso ι X.2)

theorem mean_defect (s : Mask n) (h : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R) :
    (∫ X : Pairs (T × R), L.defect s (cols ι X.1) (cols ι X.2) ∂law (T × R)) ≤
      2 * defectCost C (Fintype.card T) (Fintype.card R) q := by
  have ha : (L.A \ s).card ≤ q := (Finset.card_le_card Finset.sdiff_subset).trans L.a
  have hb : (L.B \ s).card ≤ q := (Finset.card_le_card Finset.sdiff_subset).trans L.b
  have h₀ := Haar.control0 (n := fun _ => (L.A \ s).card) (m := fun _ => (L.B \ s).card)
    (F := L.model s 0) h hr zero_le_one (L.hom s 0) (L.size ι s 0) (fun _ => ha) (fun _ => hb)
  have h₁ := Haar.control1 (n := fun _ => (L.A \ s).card) (m := fun _ => (L.B \ s).card)
    (F := L.model s 1) h hr zero_le_one (L.hom s 1) (L.size ι s 1) (fun _ => ha) (fun _ => hb)
  unfold defect
  rw [integral_add (Haar.columns_integrable ι (fun W V => D₀ W V (L.model s 0))
        (D₀_continuous _))
      (Haar.columns_integrable ι (fun W V => D₁ W V (L.model s 1)) (D₁_continuous _)),two_mul]
  simpa only [D₀,D₁,defectCost,Fintype.card_prod,mul_one] using add_le_add h₀ h₁

theorem mean_residual (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (h : OrbitBounds ι C)
    (hr : 2 ≤ Fintype.card R) :
    (∫ X : Pairs (T × R), L.residual η (cols ι X.1) (cols ι X.2) ∂law (T × R)) ≤
      2 * defectCost C (Fintype.card T) (Fintype.card R) q := by
  have he := avg_mono h₀ h₁ (fun s => L.mean_defect ι s h hr)
  rw [avg_const] at he
  unfold residual avg
  rw [integral_finsetSum _ (fun s _ => (L.defect_integrable ι s).const_mul (prob η s))]
  simp only [integral_const_mul]
  exact he

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
