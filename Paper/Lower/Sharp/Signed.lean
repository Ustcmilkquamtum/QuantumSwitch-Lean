import Paper.Lower.Sharp.Charge
import Paper.Lower.Estimate.Residual

/-! # Both signs of the mixed terms via the opposite control polynomial -/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n : ℕ} (L : Plan T R q n) (ι : T ↪ T × R) {C η : ℝ}

def signedCharge (σ C : ℝ) (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  let u := Estimate.flatten (v0 (L.model s 0) W V)
  let v := Estimate.flatten (v1 (L.model s 1) W V)
  let x := Estimate.flatten (w0 (L.model s 0) W V)
  let y := Estimate.flatten (w1 (L.model s 1) W V)
  let κ := rate (Fintype.card T) (Fintype.card R) q
  charge κ C ((σ : ℂ) • y) (u-x) + charge κ C ((σ : ℂ) • x) (v-y)

theorem signed_control (σ : ℝ) (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R) (s : Mask n) :
    Controlled (fun X : Pairs (T × R) => signedCharge L σ C s (cols ι X.1) (cols ι X.2)) := by
  let P := L.model s 0
  let Q := L.model s 1
  let A (p : Records L.c × R × R) :=
    Pattern.scale T R • Haar.opened (P p.1) p.2.1 p.2.2
  let B (p : Records L.c × R × R) :=
    Pattern.scale T R • Haar.reverseOpen (Q p.1) p.2.1 p.2.2
  let a := (L.A \ s).card
  let b := (L.B \ s).card
  have ha : a ≤ q := (Finset.card_le_card Finset.sdiff_subset).trans L.a
  have hb : b ≤ q := (Finset.card_le_card Finset.sdiff_subset).trans L.b
  have hA (p) : Haar.Lowered a b (A p) := by
    apply Haar.Lowered.smul
    unfold Haar.opened
    exact Haar.Lowered.sum _ fun i _ => Haar.Lowered.sum _ fun j _ =>
      Haar.Lowered.sum _ fun u _ => (L.hom s 0 p.1 i j).mixed_degree _ _
  have hB (p) : Haar.Lowered a b (B p) := by
    apply Haar.Lowered.smul
    unfold Haar.reverseOpen
    exact Haar.Lowered.sum _ fun i _ => Haar.Lowered.sum _ fun j _ =>
      Haar.Lowered.sum _ fun u _ => (L.hom s 1 p.1 i j).mixed_degree _ _
  have h₀ := charge_forward ι H hr (F := P) (L.hom s 0) (L.size ι s 0) ha hb
    (fun p => (σ : ℂ) • B p) (fun p => (hB p).smul _)
  have h₁ := charge_backward ι H hr (F := Q) (L.hom s 1) (L.size ι s 1) ha hb
    (fun p => (σ : ℂ) • A p) (fun p => (hA p).smul _)
  have e₀ (W V : StiefelArray T R) : Estimate.flatten (v0 P W V) - Estimate.flatten (w0 P W V) =
      fun p => Haar.factor T R * Haar.defect0 (P p.1) W V p.2.1 p.2.2 :=
    funext fun p => v0_sub P W V p.1 p.2.1 p.2.2
  have e₁ (W V : StiefelArray T R) : Estimate.flatten (v1 Q W V) - Estimate.flatten (w1 Q W V) =
      fun p => Haar.factor T R * Haar.defect1 (Q p.1) W V p.2.1 p.2.2 :=
    funext fun p => v1_sub Q W V p.1 p.2.1 p.2.2
  unfold signedCharge
  dsimp only
  simp only [P,Q] at e₀ e₁
  simp_rw [e₀,e₁]
  simp only [A,B,P,Q,Haar.opened,Haar.reverseOpen,map_smul,map_sum,smul_eq_mul] at h₀ h₁
  simpa only [Pi.smul_def,smul_eq_mul,Estimate.flatten,w0,w1] using h₀.add h₁

theorem signed_mean_control (σ : ℝ) (H : Haar.OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    Controlled (fun X : Pairs (T × R) =>
      avg η (fun s => signedCharge L σ C s (cols ι X.1) (cols ι X.2))) := by
  have h := signed_control L ι σ H hr
  unfold avg
  refine ⟨continuous_finsetSum _ fun s _ => continuous_const.mul (h s).regular,?_⟩
  rw [integral_finsetSum _ (fun s _ =>
    (Haar.pair_integrable (h s).regular).const_mul (prob η s))]
  refine Finset.sum_nonpos fun s _ => ?_
  rw [integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (prob_nonneg h₀ h₁ s) (h s).bound

end

end QuantumSwitch.Paper.Lower.Sharp
