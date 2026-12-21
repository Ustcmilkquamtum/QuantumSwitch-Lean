import Accuracy.Optimal.Shared.Rank
import Accuracy.Optimal.Shared.RouteBound
import Accuracy.Optimal.Shared.RowTail
import Accuracy.Optimal.Shared.ValueBound
import Verification.Audit

/-! # The finite retirement instrument and its first-row bounds -/

open Matrix QIT QuantumSwitch QuantumSwitch.Gaussian QuantumSwitch.Young
open QuantumSwitch.Accuracy.Optimal.Shared
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

/- A single finite instrument works for every live projection, choice of
probabilities and admissible direction.  Its identity effect is the
projection onto the retained input space. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n R : ℕ)
    (hr : Fintype.card T ≤ R) :
    ∃ F : SphereRule T (n+1) (3*R), ∀ Q : CMatrix T, IsStarProjection Q →
      ∀ (ph pa : ℝ), 0 ≤ ph → 0 ≤ pa → ph + pa ≤ 1 → ∀ x₀ : T,
      (∑ r, (F.route Q x₀ ph pa r)ᴴ * F.route Q x₀ ph pa r =
        (1 : CMatrix T) ⊗ₖ retained n R Q) ∧
      (∀ r, (1 - F.routeQ Q r).rank * R + F.routeLen r ≤
          (1 - Q).rank * R + n + 1) ∧
      (∀ (w : T → ℂ), lengthSq w ≤ 1 → ∀ η θ : ℝ, 0 ≤ η → η ≤ 1/4 →
        pa * (Real.exp θ - 1) ≤ ph * η →
        ∑ r, (F.route Q x₀ ph pa r)ᴴ *
          (releaseFactor w θ r ⊗ₖ liveValue (F.routeLen r) R (F.routeQ Q r) w η) *
          F.route Q x₀ ph pa r ≤ (1 : CMatrix T) ⊗ₖ liveValue n R Q w η) := by
  obtain ⟨F⟩ := sphereRule_exists T (n+1) (3*R)
  have hR := Fintype.card_pos.trans_le hr
  exact ⟨F,fun Q hq ph pa hp ha ht x₀ =>
    ⟨F.route_complete hq hR hp ha ht x₀,F.route_rank Q,
      fun _ hw _ _ hn hb hc => F.route_bound hq hr hp ha ht x₀ hw hn hb hc⟩⟩

/- The same quadrature covers all list lengths up to q. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (q : ℕ) :
    ∃ F : RowRule T q, ∀ n ≤ q, ∀ h : ℕ, 0 < h → ∀ θ : ℝ, 0 ≤ θ →
      1 - rowCut T n (h-1) ≤
        (symDimension (Fintype.card T) h * Real.exp (-θ*h)) •
          (∑ j, F.weight j • wordPower n (boost (F.sample j) θ)) := by
  obtain ⟨F⟩ := rowRule_exists T q
  exact ⟨F,fun _ hn _ hh _ ht => F.row_bound hn hh ht⟩

run_cmd do
  for n in [``rowCut_kernel, ``rowCut_fixed_iff_sym_zero, ``symTotal_lower,
    ``sphereRule_exists, ``SphereRule.complete, ``SphereRule.kraus_complete,
    ``SphereRule.kraus_negative, ``SphereRule.process_complete, ``SphereRule.process_bound,
    ``SphereRule.route_support, ``SphereRule.route_rank, ``SphereRule.route_complete,
    ``SphereRule.route_bound, ``retained_le_liveValue, ``liveValue_empty,
    ``rowRule_exists, ``RowRule.row_bound, ``equal_split_tail] do
    Verification.checkTheorem n
