import Accuracy.Score.Excess
import Accuracy.Score.Energy

/-!
# Lost squared mass under projection of the raw coefficients

The projector is applied before the erasure factors. In particular it is
independent of the unknown matrix, so the surviving data remain holomorphic.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {A B I : Type} [Fintype I] [DecidableEq I] [Fintype B]
  {K L : CMatrix I} {p α β : ℝ} {m q : ℕ}

theorem mass_scale {X : Matrix I B ℂ} {R : CMatrix I} {b : ℝ}
    (h : Rᴴ*R ≤ b • (1 : CMatrix I)) : mass (R*X) ≤ b * mass X := by
  rw [mass, mass, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ X Xᴴ]
  have he := pair_mono h (posSemidef_self_mul_conjTranspose X).nonneg
  rwa [Matrix.smul_mul, Matrix.one_mul, real_trace_smul] at he

theorem forward_bound (h : Test p K L) (m : ℕ) :
    (liftR m L)ᴴ * liftR m L ≤ (2*p) • (1 : CMatrix (I × Words m I)) := by
  rw [liftR_adjoint h.positive, liftR_mul, ← liftR_one]
  exact liftR_mono (by simpa only [h.hermitian] using h.upper) _

theorem pulled_mass (h : Test p K L) (hp : 0 < p) (α : ℝ)
    (X : Matrix (I × Words m I) B ℂ) :
    mass (high α (Γ I m) * liftR m L⁻¹ * X) =
      (pulled α L m * (X*Xᴴ)).trace.re := by
  let P := high α (Γ I m)
  let R := liftR m L⁻¹
  have he : (P*R)ᴴ * (P*R) = pulled α L m := by
    rw [conjTranspose_mul, show Rᴴ = R from liftR_adjoint
      (h.posDef hp).inv.posSemidef.nonneg m, show Pᴴ = P from high_adjoint _ _,
      Matrix.mul_assoc, ← Matrix.mul_assoc P, show P * P = P from high_square _ _]
    exact (Matrix.mul_assoc ..).symm
  change mass (P*R*X) = _
  rw [mass, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    he, Matrix.mul_assoc]

def failure (F : B → Branch I m q) (K L : CMatrix I) : CMatrix (I × Words m I) :=
  ∑ b, recordState (F b) K L

theorem failure_nonneg (F : B → Branch I m q) (K L : CMatrix I) : 0 ≤ failure F K L :=
  Finset.sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg

theorem failure_mass (F : B → Branch I m q) (K L : CMatrix I) :
    (failure F K L).trace.re = ∑ b, mass (recordVector (F b) K L) := by
  rw [failure, Matrix.trace_sum, Complex.re_sum]; rfl

def project (α : ℝ) (F : B → Branch I m q) : B → Branch I m q :=
  fun b => high α (Γ I m) * F b

def keep (α : ℝ) (F : B → Branch I m q) : B → Branch I m q :=
  fun b => low α (Γ I m) * F b

omit [Fintype B] in
theorem keep_low (F : B → Branch I m q) (α : ℝ) (b : B) :
    low α (Γ I m) * keep α F b = keep α F b := by
  rw [keep, ← Matrix.mul_assoc, low_square]

omit [Fintype B] in
theorem keep_vector (F : B → Branch I m q) (K L : CMatrix I) (α : ℝ) (b : B) :
    recordVector (keep α F b) K L =
      recordVector (F b) K L - recordVector (project α F b) K L := by
  rw [keep, low, Matrix.sub_mul, Matrix.one_mul, project,
    recordVector, Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable [Nonempty I]

theorem lost_one (h : Test p K L) (hp : 0 < p) (α : ℝ) (H : Branch I m q) :
    mass (recordVector (high α (Γ I m) * H) K L) ≤
      2*p * (pulled α L m * recordState H K L).trace.re := by
  have he : recordVector (high α (Γ I m) * H) K L =
      liftR m L * (high α (Γ I m) * liftR m L⁻¹ * recordVector H K L) := by
    rw [recordVector, ← Matrix.mul_assoc, transport h hp]
    simp only [recordVector, Matrix.mul_assoc]
  rw [he, recordState, ← pulled_mass h hp]
  exact mass_scale (forward_bound h m)

theorem lost (h : Test p K L) (hp : 0 < p) (ha : 0 < α)
    (hm : (m : ℝ) ≤ β * (Fintype.card I : ℝ)^2)
    (F : B → Branch I m q) {W : CMatrix (Words m I)} (hw : 0 ≤ W) :
    (failure (project α F) K L).trace.re ≤
      2 * (β / α * ((failure F K L).trace.re + p * W.trace.re) +
        traceNorm (excess L (failure F K L) W)) := by
  rw [failure_mass]
  refine (Finset.sum_le_sum (fun b _ => lost_one h hp α (F b))).trans ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
  refine (mul_le_mul_of_nonneg_left (pulled_failure h hp ha hm
    (failure_nonneg F K L) hw) (by positivity : 0 ≤ 2*p)).trans ?_
  rw [← mul_assoc, mul_assoc (2 : ℝ) p, mul_inv_cancel₀ hp.ne', mul_one]

omit [Nonempty I] in
theorem change_norm (F : B → Branch I m q) (K L : CMatrix I) (α : ℝ) :
    traceNorm (failure F K L - failure (keep α F) K L) ≤
      2 * Real.sqrt (failure F K L).trace.re *
        Real.sqrt (failure (project α F) K L).trace.re +
      (failure (project α F) K L).trace.re := by
  rw [failure_mass, failure_mass]
  unfold failure recordState
  simp_rw [keep_vector]
  rw [← Finset.sum_sub_distrib]
  exact (traceNorm_sum_le_sum_traceNorm _ _).trans (change_sum
    (A := fun _ : B => I × Words m I) (B := fun _ => Unit) Finset.univ
    (fun b => recordVector (F b) K L) (fun b => recordVector (project α F b) K L))

end QuantumSwitch.Accuracy.Score
