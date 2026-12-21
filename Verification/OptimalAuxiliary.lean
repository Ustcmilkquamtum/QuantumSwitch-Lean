import Accuracy.Optimal.Shared.Auxiliary.RoutingLaw
import Accuracy.Optimal.Shared.Auxiliary.HaarMeasurement
import Verification.Audit

/-!
# Lemmas S5.6 and S5.7 of the Draft 3 note

These checks keep the full probability parameters, both retirement
modes, the countable event law and the two tests on all tensor and
holomorphic polynomial degrees.
-/

open Matrix QIT MeasureTheory QuantumSwitch QuantumSwitch.Gaussian
open QuantumSwitch.Accuracy.Optimal
open QuantumSwitch.Accuracy.Lower (overlap)
open Shared Shared.Auxiliary Shared.Auxiliary.Retirer Moments
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

/- One rule per helper length, selected before all the probabilities,
directions, programs and external registers. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (R : ℕ)
    (hr : Fintype.card T ≤ R) :
    ∃ P : Retirer T R, ∀ ph pa : ℝ, 0 < ph → 0 < pa → ph+pa ≤ 1 →
    (∀ d : Bool, ∀ q : ℕ, ∀ X : Register, ∀ p : P.Program d q 0 0 1 X,
      ∀ ξ : Wires T X 0 0 → ℂ,
        ((p.outcomes ph pa [] ξ).map (fun z => lengthSq z.vec)).sum = lengthSq ξ ∧
        ∀ z ∈ p.outcomes ph pa [] ξ, z.kept R ∧ z.directions.length ≤ q/R ∧
          Valid R d q z.helpers z.released z.live z.directions) ∧
    ∀ q : ℕ, ∀ X : Register, ∀ p : P.Program true q 0 0 1 X, ∀ ξ : Wires T X 0 0 → ℂ,
      (∀ (w : T → ℂ), lengthSq w = 1 → ∀ η θ : ℝ, 0 < η → η ≤ 1/4 → 0 < θ →
        pa * (Real.exp θ - 1) ≤ ph * η →
        ((p.outcomes ph pa [] ξ).map
          (Leaf.cost fun j => NormedSpace.exp (θ • collectiveOp j (ray w)))).sum ≤
          Real.exp (6*η*R) * lengthSq ξ) ∧
      ∀ h : ℕ, multiplier ph pa * R ≤ h →
        ((p.outcomes ph pa [] ξ).map (fun z => lengthSq (Program.badVector h z))).sum ≤
          Real.exp (-(R : ℝ)) * lengthSq ξ :=
  retirement T R hr

/- The direction log records the actual units, including their pairwise
orthogonality in the shrinking mode. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {R q : ℕ} (P : Retirer T R) (hr : 0 < R) (d : Bool) (ph pa : ℝ) (X : Register)
    (p : P.Program d q 0 0 1 X) (ξ : Wires T X 0 0 → ℂ) :
    ∀ z ∈ p.outcomes ph pa [] ξ,
      z.helpers + z.released + z.directions.length * R ≤ q ∧
      (1-z.live).rank ≤ z.directions.length ∧
      (∀ v ∈ z.directions, lengthSq v = 1) ∧
      (d = false → z.live = 1) ∧
      (d = true → ∀ v ∈ z.directions, z.live *ᵥ v = 0) ∧
      (d = true → z.directions.Pairwise (fun v w => star v ⬝ᵥ w = 0)) := by
  intro z hz
  have e := (p.kept hr ξ hz).2.2
  exact ⟨e.spent,e.lost,e.unit,e.fixed,e.removed,e.pairwise⟩

/- The helper and test probabilities apply to the active projection.
Failure is explicit. -/
example {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {R : ℕ} {Q : CMatrix T} {ph pa : ℝ} (P : Retirer T R)
    (n : ℕ) (hq : IsStarProjection Q) (hr : 0 < R)
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) :
    let M := P.effect (n:=n) ph pa Q
    let B := retained n R Q
    M .test = pa • (Q ⊗ₖ B) ∧
    (∑ o, M (.helper o)) = ph • (Q ⊗ₖ B) ∧
    M .testFail = pa • ((1-Q) ⊗ₖ B) ∧
    M .helperFail = ph • ((1-Q) ⊗ₖ B) ∧
    M .ignore = (1-ph-pa) • ((1 : CMatrix T) ⊗ₖ B) :=
  P.probabilities n hq hr hh ha ht

/- Compression to the next live space with the penalty for the unit
direction reported on this outcome. -/
example {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {R n : ℕ} (F : SphereRule T (n+1) (3*R)) {Q : CMatrix T}
    (d : Bool) (hq : IsStarProjection Q) (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o, reportedLoss F Q w η o • ((F.process Q o)ᴴ *
      baseValue (F.nextLen o) R (F.nextQ d Q o) w η * F.process Q o) ≤
      (Q * damp w η * Q) ⊗ₖ baseValue n R Q w η :=
  active_gate F d hq hr hw ha hb

/- A genuine countably additive measure, with the complex linear and
Laplace identities for the same choice of density. -/
example (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    ∃ F : (T × T → ℂ) → CMatrix (Words n T),
      (∀ s, 0 ≤ event F s) ∧ event F Set.univ = 1 ∧
      (∀ s, event F (s ∩ {K | 0 ≤ K}) = event F s) ∧
      (∀ s : ℕ → Set (CMatrix T), (∀ i, MeasurableSet (s i)) →
        Pairwise (fun i j => Disjoint (s i) (s j)) →
        HasSum (fun i => event F (s i)) (event F (⋃ i, s i))) ∧
      (∀ H : CMatrix T, test F (fun K => (H*K).trace) =
        (∑ i : Fin n, atSite i H) + (Fintype.card T * H.trace) • (1 : CMatrix (Words n T))) ∧
      ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
        test F (fun K => Complex.exp (H*K).trace) =
          ((1-H).det⁻¹)^Fintype.card T • wordPower n (1-H)⁻¹ := by
  obtain ⟨F,h,hl,he⟩ := collective T n
  exact ⟨F,h.positive,h.total,h.support,h.additive,hl,he⟩

/- Multiplicities, degree changes and arbitrary invariant summands. -/
example {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
    (L : Layers) (R : WordAct T X) (B : Matrix (L.Space T) X ℂ)
    (hb : Bᴴ * B = 1) (hm : ∀ A, B * R.act A = L.action A * B) :
    ∃ F, Readout F ∧
      (∀ H, test F (fun K => (H*K).trace) = R.gen H +
        (Fintype.card T * H.trace) • (1 : CMatrix X)) ∧
      ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
        test F (fun K => Complex.exp (H*K).trace) =
          ((1-H).det⁻¹)^Fintype.card T • R.act (1-H)⁻¹ := by
  have h := summand L R B hb hm
  exact ⟨_,h.toReadout,h.linear,h.laplace⟩

/- The embedding preserves every Haar pairing and realizes the right
translation on all polynomials of total degree at most q. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (q : ℕ) :
    ∃ (F : (T × T → ℂ) → CMatrix (Coords T q))
      (V : Polys T q →ₗ[ℂ] (Coords T q → ℂ)), Readout F ∧ ∀ p r : Polys T q,
      overlap (V p) (V r) = Haar.pairing (evalPoly p) (evalPoly r) ∧
      (∀ H : CMatrix T, overlap (V p) (test F (fun K => (H*K).trace) *ᵥ V r) =
        Haar.pairing (evalPoly p) (fun U => ∑ i, ∑ j, H i j * Haar.D i j (evalPoly r) U) +
          (Fintype.card T * H.trace) * Haar.pairing (evalPoly p) (evalPoly r)) ∧
      ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
        overlap (V p) (test F (fun K => Complex.exp (H*K).trace) *ᵥ V r) =
          ((1-H).det⁻¹)^Fintype.card T *
            Haar.pairing (evalPoly p) (fun U => Haar.value (U.val * (1-H)⁻¹) r.val) :=
  haar_collective T q

run_cmd do
  for n in [``retire_nonzero, ``unitize_length, ``active_gate, ``post_support,
    ``retirer_exists, ``Retirer.valid, ``Retirer.probabilities, ``Retirer.operating,
    ``Retirer.submit_total, ``Retirer.submit_bound, ``Program.total, ``Program.tilted,
    ``Program.dominates, ``Program.row, ``angle_valid, ``release_rate, ``occupation_exp,
    ``Program.valid_outcome, ``Program.born, ``Program.probability, ``Program.kept,
    ``Program.release_sum, ``Program.exceptional_sum, ``retirement,
    ``event_additive, ``event_support, ``test_event, ``readout,
    ``first_linear, ``complement_posDef, ``transform, ``collective, ``layers, ``summand,
    ``field_gen, ``field_laplace, ``field_linear, ``represent, ``haar_collective] do
    Verification.checkTheorem n
