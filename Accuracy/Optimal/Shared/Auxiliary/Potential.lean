import Accuracy.Optimal.Shared.Auxiliary.Program

/-! # Backwards induction through every private and external operation -/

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

omit [Nonempty T] in
theorem branch_factor {I : Register} (Y : I → Register) (A : ∀ i, Matrix (Y i) X ℂ)
    (total : ∑ i, (A i)ᴴ * A i = 1) (B : CMatrix (Words m T)) (C : CMatrix (Words n T)) :
    ∑ i, (localOp T m n (A i))ᴴ * factor (Y i) B C * localOp T m n (A i) =
      factor X B C := by
  simp only [localOp,factor,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [← total]
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem total (p : P.Program d q m n Q X) (hq : IsStarProjection Q)
    (hr : 0 < R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) :
    p.pull ph pa (fun _ => 1) =
      factor X (1 : CMatrix (Words m T)) (retained n R Q) := by
  induction p with
  | stop => rw [pull]
  | skip p ih => rw [pull,ih hq]
  | branch Y A h p ih =>
    rw [pull]
    simp only [fun i => ih i hq]
    exact branch_factor Y A h _ _
  | @send q m n Q X p ih =>
    rw [pull]
    simp only [fun r => ih r (post_proj (P.rule n) d hq r)]
    exact P.submit_total X m d hq hr hh ha ht

theorem tilted (p : P.Program true q m n Q X) (hq : IsStarProjection Q)
    (hr : Fintype.card T ≤ R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    {w : T → ℂ} (hw : lengthSq w ≤ 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) :
    p.pull ph pa (fun i => wordPower i (boost w θ)) ≤
      factor X (wordPower m (boost w θ)) (liveValue n R Q w η) := by
  induction p with
  | stop =>
    rw [pull]
    exact Moments.kron_mono (Matrix.PosSemidef.one.kronecker
      (wordPower_nonneg _ (boost_pos w hθ)).posSemidef)
      (retained_le_liveValue _ (Fintype.card_pos.trans_le hr) hq hw hη hb)
  | skip p ih => rw [pull]; exact ih hq
  | branch Y A h p ih =>
    rw [pull,← branch_factor Y A h]
    exact Finset.sum_le_sum fun i _ => form_mono (ih i hq) _
  | @send q m n Q X p ih =>
    rw [pull]
    refine le_trans ?_ (P.submit_bound X m hq hr hh ha ht hw hη hb hθ hc)
    exact Finset.sum_le_sum fun r _ => form_mono (ih r (post_proj (P.rule n) true hq r)) _

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
