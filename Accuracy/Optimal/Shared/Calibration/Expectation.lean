import Accuracy.Optimal.Shared.Calibration.Stabilizer

/-! # The exact scalar form of the unconditioned mean -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {c : ℝ} {P : Cuts k n} {a d : Fin n}

theorem response_covariant (P : Cuts k n) (U : Orient (Pair k) n)
    (hU : ∀ i, Commute (U i).val (mask P i)) (a d : Fin n) (p : Orient (Pair k) n) :
    response P a d (U*p) = (U a).val * response P a d p * (U d).valᴴ := by
  have hi (i) : (U i).valᴴ * (U i).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (U i).property
  have he : frame (U*p) (mask P) = frame p (mask P) := by
    unfold frame
    congr 1
    funext i
    change ((U i).val*(p i).val)ᴴ * mask P i * ((U i).val*(p i).val) = _
    rw [conjTranspose_mul,Matrix.mul_assoc _ (mask P i),← Matrix.mul_assoc (mask P i),
      ← (hU i).eq,← Matrix.mul_assoc,Matrix.mul_assoc _ (U i).valᴴ,← Matrix.mul_assoc (U i).valᴴ,hi,Matrix.one_mul]
    rfl
  have hr : resolvent (U*p) P = resolvent p P := by rw [resolvent,regular,he]; rfl
  rw [response,hr]
  change mask P a * ((U a).val*(p a).val) * _ * ((U d).val*(p d).val)ᴴ = _
  rw [← Matrix.mul_assoc,← (hU a).eq]
  simp only [response,conjTranspose_mul,Matrix.mul_assoc]

variable [NeZero k]

def responseMean (P : Cuts k n) (a d : Fin n) :=
  ∫ p, response P a d p ∂draws (Pair k) n

theorem mean_covariant (hP : Admissible c P) (U : Orient (Pair k) n)
    (hU : ∀ i, Commute (U i).val (mask P i)) (a d : Fin n) :
    (U a).val * responseMean P a d * (U d).valᴴ = responseMean P a d := by
  have hi := response_integrable hP a d
  have he := left_average U (response P a d)
  simp_rw [response_covariant P U hU] at he
  rw [integral_mul_const_of_integrable (hi.const_mul _),integral_const_mul_of_integrable hi] at he
  exact he

theorem mean_zero (hP : Admissible c P) (h : a ≠ d) : responseMean P a d = 0 := by
  let U := fun j : Fin n => if j = a then -(1 : Haar.Frame (Pair k)) else 1
  have hu (i) : Commute (U i).val (mask P i) := by
    by_cases hi : i = a
    · simp [U,hi,show (-(1 : Haar.Frame (Pair k))).val = -(1 : CMatrix (Pair k)) from rfl,
        Commute,SemiconjBy]
    simp [U,hi]
  have he := mean_covariant hP U hu a d
  simp only [U,ite_true,ite_eq_right h.symm,
    show (-(1 : Haar.Frame (Pair k))).val = -(1 : CMatrix (Pair k)) from rfl,
    show (1 : Haar.Frame (Pair k)).val = (1 : CMatrix (Pair k)) from rfl,
    Matrix.neg_mul,Matrix.one_mul,conjTranspose_one,Matrix.mul_one] at he
  ext i j
  exact neg_eq_self.mp (congrArg (fun A => A i j) he)

theorem mean_scalar (hP : Admissible c P) (a : Fin n) :
    ∃ t : ℂ, responseMean P a a = t • mask P a ∧ ‖t‖ ≤ ‖responseMean P a a‖ := by
  apply Part.commutant (hP.proj a)
  · unfold responseMean
    rw [← integral_const_mul_of_integrable (response_integrable hP a a)]
    exact integral_congr_ae (Filter.Eventually.of_forall (response_fixed hP a a))
  intro W hW
  let U := fun j : Fin n => if j = a then W else 1
  have hu (i) : Commute (U i).val (mask P i) := by
    by_cases hi : i = a
    · simpa [U,hi] using hW
    simp [U,hi]
  have he := mean_covariant hP U hu a a
  simp only [U,ite_true] at he
  change W.val * _ = _ * W.val
  calc
    _ = W.val * responseMean P a a * W.valᴴ * W.val := by
      rw [Matrix.mul_assoc _ W.valᴴ,show W.valᴴ*W.val = 1 from
        Matrix.mem_unitaryGroup_iff'.mp W.property,Matrix.mul_one]
    _ = _ := by rw [he]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
