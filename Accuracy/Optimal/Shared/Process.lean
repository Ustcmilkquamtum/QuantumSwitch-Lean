import Accuracy.Optimal.Shared.Enqueue

/-! # The finite, causal memory update at a helper input -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young Gaussian
namespace SphereRule

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {n R : ℕ} (F : SphereRule T (n+1) (3*R)) {Q : CMatrix T}

abbrev Outcome :=
  Option ({s : Finset (Fin (n+1)) // s.card = R} × Fin F.size)

def nextLen : F.Outcome → ℕ
  | none => n+1
  | some (s,_) => n+1-s.val.card

def nextQ (drop : Bool) (Q : CMatrix T) : F.Outcome → CMatrix T
  | none => Q
  | some (_,j) => if drop then shrink Q (F.sample j) else Q

def loss (w : T → ℂ) (η : ℝ) : F.Outcome → ℝ
  | none => 1
  | some (_,j) => lossFactor R η w (F.sample j)

def gate : (o : F.Outcome) → Matrix (Words (F.nextLen o) T) (Words (n+1) T) ℂ
  | none => rowCut T (n+1) (R-1)
  | some (s,j) => F.kraus s.val j

def process (Q : CMatrix T) (o : F.Outcome) :
    Matrix (Words (F.nextLen o) T) (T × Words n T) ℂ :=
  F.gate o * enqueue n R Q

theorem nextQ_proj (drop : Bool) (hq : IsStarProjection Q) (o : F.Outcome) :
    IsStarProjection (F.nextQ drop Q o) := by
  rcases o with _|⟨s,j⟩
  · exact hq
  rw [nextQ]
  split
  · exact shrink_proj hq _
  · exact hq

theorem nextQ_false (Q : CMatrix T) (o : F.Outcome) : F.nextQ false Q o = Q := by
  rcases o with _|⟨s,j⟩ <;> rfl

theorem nextQ_mul (drop : Bool) (hq : IsStarProjection Q) (o : F.Outcome) :
    F.nextQ drop Q o * Q = F.nextQ drop Q o := by
  rcases o with _|⟨s,j⟩
  · exact hq.isIdempotentElem.eq
  rw [nextQ]
  split
  · exact shrink_mul hq _
  · exact hq.isIdempotentElem.eq

theorem nextQ_cost (Q : CMatrix T) (o : F.Outcome) :
    (Q - F.nextQ true Q o).trace.re ≤ if o.isSome then (1 : ℝ) else 0 := by
  rcases o with _|⟨s,j⟩
  · simp [nextQ]
  · simpa only [nextQ,ite_true,shrink,sub_sub_cancel,Option.isSome_some] using
      trace_axis (Q *ᵥ F.sample j)

theorem nextLen_count (o : F.Outcome) :
    F.nextLen o + (if o.isSome then R else 0) = n+1 := by
  rcases o with _|⟨s,j⟩
  · simp [nextLen]
  · have hm : s.val.card ≤ n+1 := (Finset.card_le_univ s.val).trans_eq (Fintype.card_fin _)
    simp [nextLen,← s.property,Nat.sub_add_cancel hm]

theorem gate_complete (hr : 0 < R) : ∑ o, (F.gate o)ᴴ * F.gate o = 1 := by
  have h := F.complete_all hr
  rw [Finset.sum_subtype _ (fun s => show s ∈ Finset.univ.powersetCard R ↔
    s.card = R by simp)] at h
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  exact h

theorem gate_negative (hr : Fintype.card T ≤ R) {w : T → ℂ}
    (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o, F.loss w η o • ((F.gate o)ᴴ * wordPower (F.nextLen o) (damp w η) * F.gate o) ≤
      wordPower (n+1) (damp w η) := by
  have h := F.negative_all hr hw ha hb
  rw [Finset.sum_subtype _ (fun s => show s ∈ Finset.univ.powersetCard R ↔
    s.card = R by simp)] at h
  rw [Fintype.sum_option,Fintype.sum_prod_type,loss,one_smul]
  exact h

theorem process_complete (hq : IsStarProjection Q) (hr : 0 < R) :
    ∑ o, (F.process Q o)ᴴ * F.process Q o = Q ⊗ₖ retained n R Q := by
  rw [← enqueue_effect n R hq,← Matrix.mul_one (enqueue n R Q)ᴴ,
    ← F.gate_complete hr,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [process,conjTranspose_mul,Matrix.mul_assoc]

theorem process_support (drop : Bool) (hq : IsStarProjection Q) (hr : 0 < R) (o : F.Outcome) :
    retained (F.nextLen o) R (F.nextQ drop Q o) * F.process Q o = F.process Q o := by
  have he (ξ : T × Words n T → ℂ) :
      wordPower (n+1) Q *ᵥ (enqueue n R Q *ᵥ ξ) = enqueue n R Q *ᵥ ξ := by
    rw [mulVec_mulVec,enqueue_active n R hq]
  apply mulVec_injective
  funext ξ
  rw [process,← mulVec_mulVec,← mulVec_mulVec]
  rcases o with _|⟨s,j⟩
  · rw [nextQ,gate]
    apply (retained_fixed (n+1) R hq
      (rowCut T (n+1) (R-1) *ᵥ (enqueue n R Q *ᵥ ξ))).mpr
    constructor
    · rw [mulVec_mulVec,rowCut_square]
    · have hc : Commute (rowCut T (n+1) (R-1)) (wordPower (n+1) Q) := rowCut_tensor _ _ _
      rw [mulVec_mulVec,← hc.eq,← mulVec_mulVec,he]
  · exact F.kraus_active drop hq hr (enqueue_before n hr hq ξ) (he ξ) s.property j

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
