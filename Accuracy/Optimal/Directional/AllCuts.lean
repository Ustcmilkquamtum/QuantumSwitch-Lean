import Accuracy.Optimal.Directional.Middle

/-!
# The input, both cuts of every round, and the final output

The last isometry retains the environment index explicitly. Every
external measurement is allowed again after this isometry.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

variable {X Y E : Register} [NeZero k] [NeZero K] {R : ℕ}

abbrev outside (S : Setting k K q R) (a : Tag K) (Y E : Register) :=
  (E.tensor Y).tensor (S.campaign a).End

def output (S : Setting k K q R) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ) (U : Basis k) :
    Tape k q × outside S a Y E → ℂ :=
  ((1 : CMatrix (Tape k q)) ⊗ₖ
    (Iso.expose P.last ⊗ₖ (1 : CMatrix (S.campaign a).End))) *ᵥ
    prefixVector S a P F r U (Fin.last q)

theorem output_same (S : Setting k K q R) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ) (U : Basis k) :
    SameTape (prefixVector S a P F r U (Fin.last q)) (output S a P F r U) :=
  SameTape.isometry _ _ (Iso.right _ (Iso.expose_iso P.last_iso))

/-- Every cut of the physical experiment, with dimension-independent
constants and a fixed calibration at each k. -/
theorem all_cuts :
    ∃ (c H : ℝ) (hc : 0 < c) (hc' : c ≤ 1/2) (hH : 1 ≤ H),
    ∀ (k : ℕ) [NeZero k], ∃ (O : Angles k 8) (hO : CalibrationCode O c H),
    ∀ {q : ℕ} (hL : 1 ≤ load q k) (G : Geometry k) (a : Tag 8)
      {X Y E : Register} (P : Deck (Device k 8) X Y E q)
      (F : Frames k 8) (v : X → ℂ), weight v = 1 →
    ∀ U : Basis k,
      let r := P.first *ᵥ v
      let S := setup G O hc hc' hH hO hL
      let C₁ := constant 8 c H
      let C₂ := Double.rate 8 c H
      let C₅ := C₂ + 4
      (∀ i : Fin (q+1), Conclusions (prefixVector S a P F r U i)
        (load q k) C₁ C₂ C₅ (theta H) (slope H)) ∧
      (∀ s : Fin q, Conclusions (X := middleSpace S a P s) (afterA S a P F r U s)
        (load q k) C₁ C₂ C₅ (theta H) (slope H)) ∧
      Conclusions (output S a P F r U) (load q k) C₁ C₂ C₅ (theta H) (slope H) := by
  obtain ⟨c,H,hc,hc',hH,h⟩ := calibration_all
  refine ⟨c,H,hc,hc',hH,?_⟩
  intro k _
  obtain ⟨O,hO⟩ := h k
  refine ⟨O,hO,?_⟩
  intro q hL G a X Y E P F v hv U r S C₁ C₂ C₅
  have hr : weight r = 1 := (Precision.iso_weight P.first_iso _).trans hv
  have hi := conclusions G O hc hc' hH hO hL a P F r hr U
  refine ⟨hi,?_,(output_same S a P F r U).conclusions (hi (Fin.last q))⟩
  exact fun s => (middle_same S a P F r U s).symm.conclusions (hi s.succ)

end QuantumSwitch.Accuracy.Optimal.Directional
