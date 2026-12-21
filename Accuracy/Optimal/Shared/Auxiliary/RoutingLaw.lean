import Accuracy.Optimal.Shared.Auxiliary.Retirement

/-! # Exact helper, test and failure probabilities on each incoming site -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} (P : Retirer T R)
  {ph pa : ℝ}

theorem scale_prob {A B : Type} [Fintype A] [DecidableEq A] {p : ℝ} (hp : 0 ≤ p)
    (U : Matrix A B ℂ) :
    (Real.sqrt p • U)ᴴ * (Real.sqrt p • U) = p • (Uᴴ * U) := by
  simpa only [Matrix.mul_one] using prob_pull hp U 1

theorem scale_pair {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {p : ℝ} (hp : 0 ≤ p) {U : CMatrix A} {V : CMatrix B} (hu : IsStarProjection U)
    (hv : IsStarProjection V) :
    (Real.sqrt p • (U ⊗ₖ V))ᴴ * (Real.sqrt p • (U ⊗ₖ V)) = p • (U ⊗ₖ V) := by
  rw [scale_prob hp,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    show Uᴴ = U from hu.isSelfAdjoint,show Vᴴ = V from hv.isSelfAdjoint,
    hu.isIdempotentElem.eq,hv.isIdempotentElem.eq]

theorem single_helper (Q : CMatrix T) (hh : 0 ≤ ph) (pa : ℝ) (o : (P.rule n).Outcome) :
    (P.move ph pa Q (.helper o))ᴴ * P.move ph pa Q (.helper o) =
    ph • (((P.rule n).process Q o)ᴴ * (P.rule n).process Q o) := by
  change (Real.sqrt ph • (reset P.resetTo _ * (P.rule n).process Q o))ᴴ *
    (Real.sqrt ph • (reset P.resetTo _ * (P.rule n).process Q o)) = _
  rw [scale_prob hh,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (reset _ _)ᴴ,
    reset_isometry,Matrix.one_mul]

abbrev effect (ph pa : ℝ) (Q : CMatrix T) (r : P.Label n) : CMatrix (T × Words n T) :=
  (P.move ph pa Q r)ᴴ * P.move ph pa Q r

theorem probabilities (n : ℕ) (hq : IsStarProjection Q) (hr : 0 < R)
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) :
    let M := P.effect (n:=n) ph pa Q
    let B := retained n R Q
    M .test = pa • (Q ⊗ₖ B) ∧
    (∑ o, M (.helper o)) = ph • (Q ⊗ₖ B) ∧
    M .testFail = pa • ((1-Q) ⊗ₖ B) ∧
    M .helperFail = ph • ((1-Q) ⊗ₖ B) ∧
    M .ignore = (1-ph-pa) • ((1 : CMatrix T) ⊗ₖ B) := by
  have hp := retained_proj n R hq
  refine ⟨scale_pair ha hq hp,?_,scale_pair ha hq.one_sub hp,
    scale_pair hh hq.one_sub hp,scale_pair (p:=1-ph-pa) (by linarith) (IsStarProjection.one _) hp⟩
  simp only [effect,P.single_helper Q hh,← Finset.smul_sum,(P.rule n).process_complete hq hr]

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
