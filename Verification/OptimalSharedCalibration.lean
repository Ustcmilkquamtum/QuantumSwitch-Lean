import Accuracy.Optimal.Shared.Calibration.Selection
import Accuracy.Optimal.Shared.DarkCost
import Accuracy.Optimal.Shared.LinkCost
import Accuracy.Optimal.Shared.Signed
import Accuracy.Optimal.Shared.TiltLink
import Verification.Audit

/-! # Calibration after projection and signed derivative estimates -/

open QIT Matrix QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Shared Optimal.Moments Optimal.Precision
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

/- The orientations are chosen before all sixteen projections. The
corrected matrices must give exactly eight times the identity. -/
example : ∃ c B : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ O : Fin 8 → Haar.Frame (Pair k), O 0 = 1 ∧
      ∀ P Q : Fin 8 → CMatrix (Fin k), (∀ a, FactorCut (P a) c) → (∀ a, FactorCut (Q a) c) →
      ∃ (C : Fin 8 → CMatrix (Pair k)) (t : Fin 8 → ℂ),
        (∀ a, (P a ⊗ₖ Q a) * C a = C a) ∧
        (∑ a, (O a).valᴴ * C a = (8:ℂ) • (1 : CMatrix (Pair k))) ∧
        (∀ a, ‖C a‖ ≤ B) ∧ (∀ a, ‖t a‖ ≤ B) ∧
        ∀ (a d : Fin 8) (x y u v : Fin k → ℂ),
          weight x = 1 → weight y = 1 → weight u = 1 → weight v = 1 →
          ‖overlap (pairVector x y) ((C a * (O d).valᴴ -
            if a = d then t a • (P a ⊗ₖ Q a) else 0) *ᵥ pairVector u v)‖ ≤ B / Real.sqrt k := by
  obtain ⟨c,B,hc,hc',hB,k₀,h⟩ := Calibration.eight
  refine ⟨c,B,hc,hc',hB,k₀,fun k hk => ?_⟩
  obtain ⟨O,hO,ha⟩ := h k hk
  refine ⟨O,hO,fun P Q hp hq => ?_⟩
  obtain ⟨C,t,hC⟩ := ha P Q hp hq
  exact ⟨C,t,hC.range,by simpa using hC.exact_sum,hC.bounded,hC.scalar,hC.product⟩

/- The matrices and scalar coefficients are Borel functions of all
the projections, selected simultaneously for the same orientations. -/
example : ∃ c B : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ O : Fin 8 → Haar.Frame (Pair k), O 0 = 1 ∧
    ∃ (C : Calibration.Cuts k 8 → Fin 8 → CMatrix (Pair k))
      (t : Calibration.Cuts k 8 → Fin 8 → ℂ),
      Measurable C ∧ Measurable t ∧
      ∀ P Q : Fin 8 → CMatrix (Fin k), (∀ a, FactorCut (P a) c) → (∀ a, FactorCut (Q a) c) →
        Calibrated O P Q (C (P,Q)) (t (P,Q)) B := by
  obtain ⟨c,B,hc,hc',hB,k₀,h⟩ := Calibration.eight_measurable
  refine ⟨c,B,hc,hc',hB,k₀,fun k hk => ?_⟩
  obtain ⟨O,hO,f,hf,ha⟩ := h k hk
  exact ⟨O,hO,fun x => (f x).1,fun x => (f x).2,hf.fst,hf.snd,
    fun P Q hp hq => ha (P,Q) ⟨hp,hq⟩⟩

/- The directional test is uniform over outcome sets, their dominated
state decompositions and the directions chosen on each outcome. -/
example : ∀ A b : ℝ, 1 ≤ A → 0 < b → b ≤ 1/2 →
    ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ ρ : CMatrix (Tape k q), 0 ≤ ρ → ρ.trace.re ≤ 1 →
      SignedMoment ρ A (b * Real.sqrt (k / (k + load q k))) →
      ∀ {Z : Type} [Fintype Z] (σ : Z → CMatrix (Tape k q)),
      (∀ z, 0 ≤ σ z) → ∑ z, σ z ≤ ρ →
      ∀ (a : Z → Axes k) (c d : Bit), c ≠ d →
      ∃ P : Z → CMatrix (Tape k q),
        (∀ z, (signedMark q (a z) c d)ᴴ * signedMark q (a z) c d ≤
          P z ⊗ₖ (1 : CMatrix (Fin k))) ∧
        (∀ z, (P z)ᴴ = P z) ∧
        ∑ z, (σ z * ((P z)ᴴ * P z)).trace.re ≤ B * ((k + load q k) / k)^2 :=
  signed_estimate

/- A single fixed slice may keep the full auxiliary output. -/
example (K : ℕ) [NeZero K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (k : ℕ) [NeZero k] (q : ℕ) (z : ℝ), 0 ≤ z →
      ∀ (C : Precision.Circuit k K (2*q)) (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y]
        (S : Capture C X) (p : Trial K) (G : Geometry k) (O : Angles k K),
      Precision.Prior.Allowed O z G → ∀ (c d : Bit), c ≠ d →
      ∀ M : Matrix (Fin k × Y) (WireOut k K × Capture.Hidden k X) ℂ,
      ((S.wave G O p).sliced c d G O M).mass ≤
        A * ((q:ℝ) * z / k)^2 * (Film.act M (S.wave G O p).field).mass :=
  link_cost K

/- The second-moment proof even allows an arbitrary fixed matrix P. -/
example {k K n : ℕ} [NeZero k] [NeZero K] {X : Type} [Fintype X]
    {C : Precision.Circuit k K n} (S : Capture C X)
    (G : Geometry k) (O : Angles k K) (c d : Bit) (p : Trial K) (h : c ≠ d)
    (P : CMatrix (WireOut k K × Capture.Hidden k X)) :
    let x := S.wave G O p
    (∑ m, ((x.pulse (World.B K) c d m).duet
      (Film.act P (x.pulse (World.B K) c d m))).re) ≤
      4 * n * k * Real.sqrt (Film.act P x.field).mass :=
  Dark.cost G O c d p S h P

run_cmd do
  for n in [``Calibration.haar_moment, ``Calibration.link_tail, ``Calibration.spreadOut_likely,
    ``Calibration.robust, ``Calibration.corrected, ``Calibration.eight, ``calibration,
    ``Calibration.Selection.select, ``Calibration.Selection.select_some,
    ``Calibration.calibrated_closed, ``Calibration.select_code, ``Calibration.eight_measurable,
    ``Signed.common_bound, ``Signed.common_price, ``signed_estimate, ``tiltLink_inverse,
    ``mixed_bound, ``Link.tagged_cost, ``link_cost, ``Dark.back_mass, ``Dark.cost, ``dark_cost] do
    Verification.checkTheorem n
