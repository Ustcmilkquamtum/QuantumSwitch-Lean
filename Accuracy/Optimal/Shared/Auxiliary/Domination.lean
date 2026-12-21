import Accuracy.Optimal.Shared.Auxiliary.Potential

/-! # Moving a common finite mixture past the complete adaptive program -/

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

variable {I : Type} [Fintype I] {c : I → ℝ}

theorem through {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {M : CMatrix A} {N : I → CMatrix A} (h : M ≤ ∑ i, c i • N i) (U : Matrix A B ℂ) :
    Uᴴ * M * U ≤ ∑ i, c i • (Uᴴ * N i * U) := by
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using form_mono h U

omit [Nonempty T] in
theorem paid {A : CMatrix (Words m T)} {B : I → CMatrix (Words m T)}
    (h : A ≤ ∑ i, c i • B i) (X : Register) (n : ℕ) (hq : IsStarProjection Q) :
    factor X A (retained n R Q) ≤ ∑ i, c i • factor X (B i) (retained n R Q) := by
  refine (kron_left_mono (Moments.kron_mono (Matrix.PosSemidef.one (n := X.basis)) h)
    (retained_proj n R hq).nonneg).trans_eq ?_
  ext i j
  simp only [factor,Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.mul_sum,
    Finset.sum_mul,smul_mul_assoc,mul_smul_comm]

theorem dominates (ph pa : ℝ) (p : P.Program d q m n Q X) (hq : IsStarProjection Q)
    {f : Test T} {g : I → Test T} {D : ℕ} (hD : m+q ≤ D)
    (hm : ∀ j ≤ D, f j ≤ ∑ i, c i • g i j) :
    p.pull ph pa f ≤ ∑ i, c i • p.pull ph pa (g i) := by
  induction p with
  | stop => simp only [pull]; exact paid (hm _ (by omega)) _ _ hq
  | skip p ih => simp only [pull]; exact ih hq (by omega)
  | branch Y A h p ih =>
    simp only [pull,Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => through (ih j hq hD) _
  | @send q m n Q X p ih =>
    simp only [pull,Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => through (ih r (post_proj (P.rule n) d hq r) ?_) _
    cases r.isTest <;> simp <;> omega

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
