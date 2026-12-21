import Accuracy.Optimal.Shared.ProgramTilt

/-! # The measured off-diagonal row on one private history -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Lower.Frame Moments Moments.Layers

variable {k : ℕ} [NeZero k] {L : Layers} {R : ℕ} {τ η : ℝ}
    {Q D X : Bit → CMatrix (Fin k)} {c e : Bit}

def shiftedCost (F : RowRule (Fin k) (Fintype.card (Fin k)+1))
    (R : ℕ) (τ η : ℝ) (D : Bit → CMatrix (Fin k)) (P : CMatrix (Data k) → ℝ) : ℝ :=
  ∑ g, ∑ j, F.weight j * (((1-τ)⁻¹)^(2*k) *
    (groupPenalty R η (D g) (F.sample j) * P (groupShift g (F.sample j) τ)))

theorem measured_row_bound (F : RowRule (Fin k) (Fintype.card (Fin k)+1))
    (M : Matrix (L.Space (Data k)) (Fin k) ℂ)
    (hd : ∀ g, 0 ≤ D g) (hc : ∀ g, (D g).trace.re ≤ k)
    (hq : ∀ g, IsStarProjection (Q g)) (he : ∀ g, D g * Q g = 0)
    (hx : ∀ g, IsStarProjection (X g)) (hs : ∀ g, (Q g)ᵀ * X g = X g)
    (hr : k ≤ R) (ht : 0 < τ) (htb : τ ≤ 1/4) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (hne : c ≠ e) :
    hsMass (L.markedSum (rowLeft c) (rowRight e) (rowFilter (X c) (X e)) M) ≤
      (112/τ * R)^2 * hsMass M + (32/τ)^2 * Real.exp (-3*R) *
        shiftedCost F R τ η D (fun P => hsMass (L.action P * M)) := by
  let S (x : Data k × Data k → ℂ) := scoreSum F R τ η (collectiveK x) D
  let b : ℝ := (112/τ * R)^2
  let d : ℝ := (32/τ)^2 * Real.exp (-3*R)
  have hh (x : Data k × Data k → ℂ) :
      ‖symbolSum (rowLeft c) (rowRight e) (rowFilter (X c) (X e)) x‖^2 ≤ b+d*S x := by
    have hz : 0 ≤ collectiveK x := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    rw [rowBlock_symbol]
    refine (pow_le_pow_left₀ (norm_nonneg _) (compressed_row_norm c e hz hq hx hs) 2).trans ?_
    have hl := program_envelope F hz hd
      (by simpa only [Fintype.card_fin] using hc) hq he
      (by simpa only [Fintype.card_fin] using hr) ht ha hb (by norm_num : (0 : ℝ) ≤ 2)
    refine hl.trans_eq ?_
    unfold S b d
    rw [show Fintype.card Bit = 2 by simp [Bit]]
    push_cast
    rw [show 8 * (2 : ℝ) / τ * (2 + 5) = 112/τ by ring,
      show 16 * (2 : ℝ) = 32 by norm_num,show -((2 : ℝ)+1) = -3 by norm_num]
  have hi := measured_scoreSum M F R ht.le htb η D
  have hn : ∀ p : Pair k, rowLeft c p ≠ rowRight e p := fun _ h =>
    hne (congrArg Prod.fst h)
  have hi' : Integrable (fun x => (b+d*S x) * L.measuredMass M x)
      (standard (Data k × Data k)) := by
    simp only [add_mul,mul_assoc]
    exact ((L.measuredMass_mean M).1.const_mul b).add (hi.1.const_mul d)
  refine (L.markedSum_bound _ _ hn _ M hh hi').trans_eq ?_
  simp only [add_mul,mul_assoc]
  rw [integral_add ((L.measuredMass_mean M).1.const_mul b) (hi.1.const_mul d),
    integral_const_mul,integral_const_mul,(L.measuredMass_mean M).2,hi.2]
  rw [← mul_assoc ((32/τ)^2)]
  rfl

def haarMass (f : Basis k → Fin k → ℂ) : ℝ :=
  ∫ U, weight (f U) ∂unitaryHaarMeasure

def sampleCost (f : CMatrix (Data k) → Fin k → ℂ) (P : CMatrix (Data k)) : ℝ :=
  haarMass fun U => f (U.val * P)

theorem polynomial_row_bound (F : RowRule (Fin k) (Fintype.card (Fin k)+1))
    (f : CMatrix (Data k) → Fin k → ℂ) (hf : ∀ x, Algebraic (fun U => f U x))
    (hd : ∀ g, 0 ≤ D g) (hc : ∀ g, (D g).trace.re ≤ k)
    (hq : ∀ g, IsStarProjection (Q g)) (he : ∀ g, D g * Q g = 0)
    (hx : ∀ g, IsStarProjection (X g)) (hs : ∀ g, (Q g)ᵀ * X g = X g)
    (hr : k ≤ R) (ht : 0 < τ) (htb : τ ≤ 1/4) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (hne : c ≠ e) :
    haarMass (derivativeRow c e (X c) (X e) (fun U => f U.val)) ≤
      (112/τ * R)^2 * haarMass (fun U => f U.val) + (32/τ)^2 * Real.exp (-3*R) *
        shiftedCost F R τ η D (sampleCost f) := by
  obtain ⟨L,a,M,h⟩ := realize f hf
  have h' : f = sample a M := funext h
  rw [h']
  have bound := measured_row_bound F (embed a * M) hd hc hq he hx hs hr ht htb ha hb hne
  simp_rw [marked_mass,sample_mass,tilted_sample_mass] at bound
  exact bound

end QuantumSwitch.Accuracy.Optimal.Shared
