import Accuracy.Score.Wirtinger.Product
import Accuracy.Score.Transport

/-!
# The two terms in (scoreproduct)

The right side contains the unmodified physical erasure vector and
the inverse erasure metric at exactly one lost position.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {K L : CMatrix I} {m q : ℕ} {p : ℝ}

omit [DecidableEq A] in
theorem pair_cross (v w : Matrix (I × A) Unit ℂ) (T : CMatrix I) (P : CMatrix A) :
    (T * partialTraceB (w * vᴴ * ((1 : CMatrix I) ⊗ₖ P))).trace =
      (vᴴ * (T ⊗ₖ P) * w).trace := by
  classical
  rw [Matrix.trace_mul_comm, ← trace_mul_kronecker_one_right_eq_partialTraceB,
    Matrix.mul_assoc _ (_ ⊗ₖ _), Matrix.kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm]

theorem record_pair (H : Branch I m q) (K L T : CMatrix I) (M : CMatrix (Words m I)) :
    ((recordVector H K L)ᴴ * (T ⊗ₖ M) * recordVector H K L).trace =
      ((ket H K)ᴴ * (T ⊗ₖ ((power m L)ᴴ * M * power m L)) * ket H K).trace := by
  have he : recordVector H K L = ((1 : CMatrix I) ⊗ₖ power m L) * ket H K := by
    rw [recordVector, ket, Matrix.mul_assoc]
  rw [he, Matrix.conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc ((1 : CMatrix I) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem insert_metric (h : Test p K L) (hp : 0 < p) (B : CMatrix I) (t : Fin m) :
    (power m L)ᴴ * site 1 (L⁻¹ * B * L⁻¹) t * power m L = site (1 - gram K) B t := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (h.posDef hp).isUnit
  rw [power_adjoint, power_site, site_power, Matrix.mul_one, gram, h.complete,
    sub_sub_cancel, h.hermitian, ← Matrix.mul_assoc L, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

theorem metric_term (H : Branch I m q) (h : Test p K L) (hp : 0 < p) (B T : CMatrix I) :
    (T * metricTerm H K B).trace = ∑ t : Fin m,
      ((recordVector H K L)ᴴ * (T ⊗ₖ site 1 (L⁻¹ * B * L⁻¹) t) * recordVector H K L).trace := by
  simp only [metricTerm, pair_cross, record_pair, insert_metric h hp]
  have hsum : T ⊗ₖ (∑ t : Fin m, site (1 - gram K) B t) =
      ∑ t : Fin m, T ⊗ₖ site (1 - gram K) B t := by
    ext i j; simp [Matrix.sum_apply, Finset.mul_sum]
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]

theorem product_rule (H : Branch I m q) (h : Test p K L) (hp : 0 < p) (hk : IsUnit K) :
    J (raw H) K =
      (∑ i, ∑ j, ((ket H K)ᴴ * (elementary i j ⊗ₖ power m (Lᴴ * L)) *
        ketD H K (lift K (center (elementary i j)))).trace) / Fintype.card I -
      (∑ i, ∑ j, ∑ t : Fin m, ((recordVector H K L)ᴴ *
        (elementary i j ⊗ₖ site 1 (L⁻¹ * center (elementary i j) * L⁻¹) t) *
        recordVector H K L).trace) / Fintype.card I := by
  simp only [J, raw_D H hk, Matrix.mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib,
    sub_div, metric_term H h hp, ketTerm, pair_cross, gram, h.complete, sub_sub_cancel]

end QuantumSwitch.Accuracy.Score.Wirtinger
