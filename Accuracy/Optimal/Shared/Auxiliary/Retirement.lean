import Accuracy.Optimal.Shared.Auxiliary.Born

/-!
# Finite causal retirement in both modes

The same choice of quadratures works for all horizons, all external
registers and all probabilities. Mode `true` removes a reported direction.
Mode `false` keeps the full space and permits repeated directions.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} {P : Retirer T R}
  {ph pa : ℝ}

namespace Program

theorem kept (p : P.Program d q 0 0 1 X) (hr : 0 < R)
    (ξ : Wires T X 0 0 → ℂ) {z : Leaf T} (hz : z ∈ p.outcomes ph pa [] ξ) :
    z.kept R ∧ z.directions.length ≤ q/R ∧
      Valid R d q z.helpers z.released z.live z.directions := by
  obtain ⟨h,s,hs,he⟩ := p.valid_outcome hr History.initial ξ hz
  rw [zero_add] at hs
  have hv := P.valid ph pa hr he
  refine ⟨h,(Nat.le_div_iff_mul_le hr).mpr ?_,{ hv with spent := hv.spent.trans hs }⟩
  exact (Nat.le_add_left _ _).trans (hv.spent.trans hs)

theorem release_sum (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    {w : T → ℂ} (hw : lengthSq w = 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) (ξ : Wires T X 0 0 → ℂ) :
    ((p.outcomes ph pa [] ξ).map
      (Leaf.cost fun j => NormedSpace.exp (θ • collectiveOp j (ray w)))).sum ≤
      Real.exp (6*η*R) * lengthSq ξ := by
  rw [p.born (IsStarProjection.one _)]
  exact p.released hr hh ha ht hw hη hb hθ hc ξ

end Program

theorem operating (P : Retirer T R) (hr : Fintype.card T ≤ R)
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) (d : Bool)
    (n : ℕ) (hq : IsStarProjection Q) :
    (∑ r : P.Label n, (P.move ph pa Q r)ᴴ * P.move ph pa Q r =
      (1 : CMatrix T) ⊗ₖ retained n R Q) ∧
    (∀ r : P.Label n, ((1 : CMatrix T) ⊗ₖ
      retained ((P.rule n).routeLen r) R (post (P.rule n) d Q r)) * P.move ph pa Q r =
        P.move ph pa Q r) ∧
    ∀ w : T → ℂ, lengthSq w ≤ 1 → ∀ η : ℝ, 0 ≤ η → η ≤ 1/4 →
      let F := P.rule n
      ∑ o, reportedLoss F Q w η o • ((F.process Q o)ᴴ *
        baseValue (F.nextLen o) R (F.nextQ d Q o) w η * F.process Q o) ≤
        (Q * damp w η * Q) ⊗ₖ baseValue n R Q w η := by
  have hR := Fintype.card_pos.trans_le hr
  exact ⟨(P.rule n).route_complete hq hR hh ha ht _,post_support _ d hq hR _ _ _,
    fun _ hw _ hη hb => active_gate _ d hq hr hw hη hb⟩

end Retirer

open Retirer

theorem retirement (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (R : ℕ)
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
          Real.exp (-(R : ℝ)) * lengthSq ξ := by
  obtain ⟨P⟩ := retirer_exists T R
  have hR := Fintype.card_pos.trans_le hr
  refine ⟨P,fun ph pa hh ha ht => ⟨?_,?_⟩⟩
  · exact fun _ _ _ p ξ => ⟨p.probability hR hh.le ha.le ht ξ,fun _ hz => p.kept hR ξ hz⟩
  · exact fun _ _ p ξ => ⟨fun _ hw _ _ hη hb hθ hc =>
      p.release_sum hr hh.le ha.le ht hw hη.le hb hθ.le hc ξ,
      fun _ hle => p.exceptional_sum hr hh ha ht hle ξ⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
