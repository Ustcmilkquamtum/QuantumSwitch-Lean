import Accuracy.Optimal.Shared.Calibration.Cuts

/-! # Almost orthogonal transported losses -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n m : ℕ} {c δ : ℝ} {P : Cuts k n}

def lost (P : Cuts k n) (a : Fin n) (b : Bool) :=
  if b then 1-P.2 a else 1-P.1 a

def part (P : Cuts k n) (a : Fin n) (b : Bool) : CMatrix (Pair k) :=
  if b then P.1 a ⊗ₖ (1-P.2 a) else (1-P.1 a) ⊗ₖ (1 : CMatrix (Fin k))

theorem part_sum (P : Cuts k n) (a : Fin n) : ∑ b, part P a b = 1 - mask P a := by
  rw [Fintype.sum_bool,← Matrix.one_kronecker_one]
  ext
  simp only [part,mask,ite_true,Bool.false_eq_true,ite_false,Matrix.kroneckerMap_apply,
    Matrix.add_apply,Matrix.sub_apply]
  ring

theorem lost_spec (h : Admissible c P) (a : Fin n) (b : Bool) :
    IsStarProjection (lost P a b) ∧ (lost P a b).rank ≤ ⌊c*k⌋₊ :=
  by
    cases b
    · exact ⟨(cut_proj (h.1 a)).one_sub,Nat.le_floor (h.1 a).loss⟩
    · exact ⟨(cut_proj (h.2 a)).one_sub,Nat.le_floor (h.2 a).loss⟩

theorem part_spec (h : Admissible c P) (a : Fin n) (b : Bool) :
    ‖part P a b‖ ≤ 1 ∧ part P a b * flank b (lost P a b) = part P a b ∧
    flank b (lost P a b) * part P a b = part P a b := by
  have hp : IsStarProjection (part P a b) := by
    cases b
    · exact proj_tensor (cut_proj (h.1 a)).one_sub (IsStarProjection.one _)
    · exact proj_tensor (cut_proj (h.1 a)) (cut_proj (h.2 a)).one_sub
  refine ⟨projection_norm hp,?_⟩
  cases b
  · exact ⟨hp.isIdempotentElem.eq,hp.isIdempotentElem.eq⟩
  simp only [part,flank,lost,ite_true,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,(cut_proj (h.2 a)).one_sub.isIdempotentElem.eq,and_self]

theorem loss_bound {A : CMatrix (Pair k)} (h : Admissible c P) (a d : Fin n)
    (ha : ThinBound ⌊c*k⌋₊ A δ) : ‖(1-mask P a)*A*(1-mask P d)‖ ≤ 4*δ := by
  have he (b e : Bool) : ‖part P a b * A * part P d e‖ ≤ δ := by
    obtain ⟨h₁,h₂⟩ := lost_spec h a b
    obtain ⟨h₃,h₄⟩ := lost_spec h d e
    obtain ⟨h₅,h₆,_⟩ := part_spec h a b
    obtain ⟨h₇,_,h₈⟩ := part_spec h d e
    have hi := ha b e _ _ h₁ h₃ h₂ h₄
    have hj := (op_contract_right h₇ _).trans ((op_contract_left h₅ _).trans hi)
    rwa [Matrix.mul_assoc _ _ (part P d e),Matrix.mul_assoc _ _ (part P d e),h₈,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,h₆] at hj
  rw [← part_sum,← part_sum,Finset.sum_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => he b e)).trans_eq ?_)
  simp
  ring

variable {T : Type} [Fintype T] [DecidableEq T]

theorem sum_projection_norm {A : Fin n → CMatrix T} (hp : ∀ i, IsStarProjection (A i))
    (hd : 0 ≤ δ) (hs : n^2*δ ≤ 2)
    (ha : ∀ i j, i ≠ j → ‖A i * A j‖ ≤ δ) : ‖∑ i, A i‖ ≤ 2 := by
  let B := ∑ i, A i
  let F := fun i j => if i = j then 0 else A i * A j
  have hh (i j) : ‖F i j‖ ≤ δ := by
    by_cases h : i = j
    · simp [F,h,hd]
    simp only [F,ite_eq_right h]
    exact ha i j h
  have he : B*B = B + ∑ i, ∑ j, F i j := by
    rw [show B = ∑ i, A i from rfl,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : A i = ∑ j, if i = j then A i else 0 := by simp
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (congrArg (· + ∑ j, F i j) hr.symm)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [F,(hp i).isIdempotentElem.eq]
    simp [h,F]
  have hf : ‖∑ i, ∑ j, F i j‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh i j)).trans ?_)
    simpa [sq,mul_assoc] using hs
  have had : Bᴴ = B := by
    simp only [B,conjTranspose_sum,fun i => show (A i)ᴴ = A i from (hp i).isSelfAdjoint]
  have hg := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [had,he] at hg
  have hz := (norm_add_le B _).trans (add_le_add le_rfl hf)
  change ‖B‖ ≤ 2
  nlinarith

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
