import Accuracy.Optimal.Moments.Excess

/-! # Removal of the first-row projection at every matrix outcome -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {R : CMatrix (Tape k q)} {T : ℝ} {F : Type} [Fintype F] [DecidableEq F]

def leftover (R : CMatrix (Tape k q)) (ξ : X × F × Tape k q → ℂ) :=
  stow X F (1-R) *ᵥ ξ

theorem Interpolates.complete (h : Interpolates R B) (hb : 0 ≤ B) (hR : Rᴴ = R)
    (hR' : R*R = R) (hq : 1 ≤ (q:ℝ)) (ht : 1 ≤ T) (hm : m ≤ k) (hne : c ≠ e)
    (hv : weight v = 1) (Z : CMatrix (Fin k)) (ξ : X × F × Tape k q → ℂ) :
    Column.mass (bundle q X F c e v Z) 1 ξ ≤
      2*terminal q (T+B) ‖Z‖ * weight ξ +
      levelPrice k q m * ‖Z‖^2 * weight (leftover R ξ) +
      4*(Column.mass (bundle q X F c e v Z) (m+1) ξ / (T*(q:ℝ)^2)^m) := by
  let d := k*((q:ℝ)*‖Z‖)^2
  let Ψ := stow X F R *ᵥ ξ
  let Φ := leftover R ξ
  let G := bundle q X F c e v Z
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.one_le (n := k)
  have he : Ψ + Φ = ξ := by
    rw [show Φ = stow X F (1-R) *ᵥ ξ by rfl,stow_sub,Matrix.sub_mulVec,Matrix.one_mulVec]
    unfold Ψ; abel
  have h₁ : Column.mass G 1 ξ ≤ 2*(Column.mass G 1 Ψ + d*weight Φ) := by
    have hc := Column.mass_add G 1 Ψ Φ
    rw [he] at hc
    have hh : Column.mass G 1 Φ ≤ d * weight Φ := by
      simpa only [pow_one] using bundle_rough hne hv Z 1 Φ
    linarith only [hc,hh]
  have h₃ : Column.mass G (m+1) Ψ ≤
      2*(Column.mass G (m+1) ξ + d^(m+1)*weight Φ) := by
    have hc := Column.mass_add G (m+1) ξ (-Φ)
    rw [show ξ + -Φ = Ψ by rw [← he]; abel,Column.mass_neg] at hc
    have hh : Column.mass G (m+1) Φ ≤ d^(m+1)*weight Φ := bundle_rough hne hv Z _ _
    linarith only [hc,hh]
  have hp := zero_lt_one.trans_le hq
  have ht' := zero_lt_one.trans_le ht
  have hs : T*(q:ℝ)^2 ≤ terminal q T ‖Z‖ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ht'.le
  have hr := lt_of_lt_of_le (by positivity) hs
  have hd : d ≤ (k:ℝ)*q * terminal q T ‖Z‖ := by
    have hx : (q:ℝ)*‖Z‖^2 ≤ terminal q T ‖Z‖ :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans (le_mul_of_one_le_left (by positivity) ht)
    exact le_trans (le_of_eq (by unfold d; ring))
      (mul_le_mul_of_nonneg_left hx (show 0 ≤ (k:ℝ)*q by positivity))
  have htB := terminal_nn (q := q) (show 0 ≤ T+B by positivity) ‖Z‖
  have hw : weight Ψ ≤ weight ξ :=
    (stow_bound (X := X) (F := F) (Bound.projection _ hR hR') ξ).trans_eq (one_mul _)
  have h₂ := (h.lifted hne hv Z hm hr ξ).trans
    (add_le_add_left (mul_le_mul (terminal_cost hb hm ‖Z‖) hw (weight_nonneg _) htB) _)
  rw [show levelPrice k q m * ‖Z‖^2 = 6*((k:ℝ)*q)^m*d by unfold levelPrice d; ring]
  exact split_cost hr (by positivity) hs (one_le_mul_of_one_le_of_one_le hk hq)
    (by unfold d; positivity) hd (weight_nonneg _) (Column.mass_nonneg _ _ _) h₁ h₂ h₃

end QuantumSwitch.Accuracy.Optimal.Moments
