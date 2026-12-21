import Accuracy.Optimal.Shared.CollectiveFinite
import Accuracy.Optimal.Shared.DirectionBell
import Accuracy.Optimal.Shared.ProgramRows
import Accuracy.Optimal.Shared.TapeCut
import Verification.Audit

/-! # The Gaussian symbol, program derivative and common tape projection -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Gaussian QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Shared Optimal.Moments Optimal.Moments.Layers
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

/- One and the same Gaussian effect has the indicated mass, transposed
first moment and transform on every homogeneous layer. -/
example (L : Layers) (T : Type) [Fintype T] [DecidableEq T] :
    meanMat (standard (T × T)) L.measureEffect = 1 ∧
    (∀ i j : T, meanMat (standard (T × T)) (fun x => collectiveK x j i • L.measureEffect x) =
      ((Fintype.card T : ℂ) * delta j i) • (1 : CMatrix (L.Space T)) +
        L.gen (Matrix.single i j 1)) ∧
    ∀ D : CMatrix T, D.PosDef →
      meanMat (standard (T × T)) (fun x => Real.exp (tiltScore D x) • L.measureEffect x) =
        (‖D.det‖⁻¹)^Fintype.card T • L.action D⁻¹ :=
  ⟨L.measure_isometry T,L.measureFirst,fun _ hd => L.measureLaplace hd⟩

/- The finite readout must be complete on the whole tape, even when the
Bell sum uses only an arbitrarily selected subset of slots. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] {q : ℕ}
    (s : Finset (Fin q)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (K : Ω → CMatrix (Words q T)) (v : Ω → T → ℂ),
      (∀ j, weight (v j) = 1) ∧ (∑ j, (K j)ᴴ * K j = 1) ∧
        (∑ i ∈ s, Score.port (1 : CMatrix T) i) ≤
          ((Fintype.card T : ℝ)^2 + s.card) • ∑ j, ray (v j) ⊗ₖ ((K j)ᴴ * K j) :=
  direction_bell_subset T s

/- The test projection is chosen before both the frame and the free
direction. The exceptional weight must hold pointwise in the frame. -/
example : ∀ A : ℝ, 1 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ (P : Chain k q), P.Controlled A →
      ∃ R : CMatrix (Tape k q), Rᴴ = R ∧ R * R = R ∧
        (∀ (c e : Bit), c ≠ e → ∀ v : Fin k → ℂ, weight v = 1 →
          ∀ (Z : CMatrix (Fin k)) (m : ℕ), m ≤ k → ∀ r : ℝ, 0 < r →
          ∀ ξ : Tape k q → ℂ,
            Column.mass (symbol q c e v Z) 1 (R *ᵥ ξ) ≤
              (r + m * (B*k*load q k*‖Z‖^2)) * weight (R *ᵥ ξ) +
                Column.mass (symbol q c e v Z) (m+1) (R *ᵥ ξ) / r^m) ∧
        ∀ V : Basis k, weight (((1-R) ⊗ₖ (1 : CMatrix P.Last)) *ᵥ P.run V) ≤
          Real.exp (-(k*load q k)) := tape_cut

/- The same tilt direction works across all histories in the premise.
Both projectors in the derivative row may depend on the history. -/
example {k R : ℕ} [NeZero k] {J : Type} [Fintype J] {τ η : ℝ}
    (f : J → CMatrix (Data k) → Fin k → ℂ) (hf : ∀ z x, Algebraic (fun U => f z U x))
    {D Q X : J → Bit → CMatrix (Fin k)} (hd : ∀ z g, 0 ≤ D z g)
    (hc : ∀ z g, (D z g).trace.re ≤ k) (hq : ∀ z g, IsStarProjection (Q z g))
    (he : ∀ z g, D z g * Q z g = 0) (hx : ∀ z g, IsStarProjection (X z g))
    (hs : ∀ z g, (Q z g)ᵀ * X z g = X z g)
    (hr : k ≤ R) (ht : 0 < τ) (htb : τ ≤ 1/4) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    {c e : Bit} (hne : c ≠ e)
    (hm : ∀ g (w : Fin k → ℂ), lengthSq w = 1 →
      ∑ z, groupPenalty R η (D z g) w *
        (∫ V : Basis k, weight (f z (V.val * groupShift g w τ)) ∂unitaryHaarMeasure) ≤
          Real.exp (2*η*R)) :
    (∫ V : Basis k, ∑ z, weight (derivativeRow c e (X z c) (X z e)
      (fun U => f z U.val) V) ∂unitaryHaarMeasure) ≤
      (112/τ * R)^2 * ((∫ V : Basis k, ∑ z, weight (f z V.val) ∂unitaryHaarMeasure) +
        Real.exp (-(R : ℝ))) :=
  program_derivative_row f hf hd hc hq he hx hs hr ht htb ha hb hne hm

run_cmd do
  for n in [``collectiveIso_intertwine, ``collectiveIso_isometry, ``collectiveFirst,
    ``collectiveLaplace, ``Layers.measure_isometry, ``Layers.measureFirst,
    ``Layers.measureLaplace, ``RowRule.first_quadrature,
    ``direction_bell, ``direction_bell_subset, ``program_norm_tail,
    ``program_moment_cost, ``program_derivative_row,
    ``TapeLayout.trim_interp, ``TapeLayout.trim_tail, ``tape_cut] do
    Verification.checkTheorem n
