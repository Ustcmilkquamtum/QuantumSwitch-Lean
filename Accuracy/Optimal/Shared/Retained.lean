import Accuracy.Optimal.Shared.Active
import Accuracy.Optimal.Shared.RetireOrth

/-! # The support projection of the current private memory -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T} {n R : ℕ}

def retained (n R : ℕ) (Q : CMatrix T) : CMatrix (Words n T) :=
  rowCut T n (R-1) * wordPower n Q

omit [DecidableEq T] in
theorem wordPower_proj (n : ℕ) (hq : IsStarProjection Q) :
    IsStarProjection (wordPower n Q) := by
  refine ⟨?_,?_⟩
  · change wordPower n Q * wordPower n Q = _
    rw [← wordPower_mul,hq.isIdempotentElem.eq]
  · change (wordPower n Q)ᴴ = _
    rw [wordPower_adjoint,show Qᴴ = Q from hq.isSelfAdjoint]

theorem rowCut_proj (T : Type) [Fintype T] [DecidableEq T] (n h : ℕ) :
    IsStarProjection (rowCut T n h) :=
  ⟨rowCut_square _ _ _,rowCut_adjoint _ _ _⟩

theorem retained_proj (n R : ℕ) (hq : IsStarProjection Q) :
    IsStarProjection (retained n R Q) :=
  (rowCut_proj T n _).mul (wordPower_proj n hq) (rowCut_tensor _ _ _)

theorem retained_rows (n R : ℕ) (Q : CMatrix T) :
    rowCut T n (R-1) * retained n R Q = retained n R Q := by
  rw [retained,← Matrix.mul_assoc,rowCut_square]

theorem retained_active (n R : ℕ) (hq : IsStarProjection Q) :
    wordPower n Q * retained n R Q = retained n R Q := by
  have h : Commute (rowCut T n (R-1)) (wordPower n Q) := rowCut_tensor _ _ _
  rw [retained,← Matrix.mul_assoc,← h.eq,Matrix.mul_assoc,← wordPower_mul,hq.isIdempotentElem.eq]

theorem retained_fixed (n R : ℕ) (hq : IsStarProjection Q) (ξ : Words n T → ℂ) :
    retained n R Q *ᵥ ξ = ξ ↔
      rowCut T n (R-1) *ᵥ ξ = ξ ∧ wordPower n Q *ᵥ ξ = ξ := by
  constructor
  · intro h
    constructor
    · rw [← h,mulVec_mulVec,retained_rows]
    · rw [← h,mulVec_mulVec,retained_active n R hq]
  · rintro ⟨hr,ha⟩
    rw [retained,← mulVec_mulVec,ha,hr]

theorem removeRow_active (s : Finset (Fin n)) (hq : IsStarProjection Q) (v : T → ℂ)
    {ξ : Words n T → ℂ} (hx : wordPower n Q *ᵥ ξ = ξ) :
    wordPower (n-s.card) Q *ᵥ (removeRow s v *ᵥ ξ) = removeRow s v *ᵥ ξ := by
  have he : removeRow s v *ᵥ ξ =
      wordPower (n-s.card) Q *ᵥ (removeRow s (Q *ᵥ v) *ᵥ ξ) := by
    calc
      _ = removeRow s v *ᵥ (wordPower n Q *ᵥ ξ) := by rw [hx]
      _ = _ := by rw [mulVec_mulVec,removeRow_tensor,show Qᴴ = Q from hq.isSelfAdjoint,
        ← mulVec_mulVec]
  rw [he,mulVec_mulVec,← wordPower_mul,hq.isIdempotentElem.eq]

theorem removeRow_shrink (s : Finset (Fin n)) (hq : IsStarProjection Q) (v : T → ℂ)
    {ξ : Words n T → ℂ} (hx : wordPower n Q *ᵥ ξ = ξ)
    (hr : rowCut T n s.card *ᵥ ξ = ξ) :
    wordPower (n-s.card) (shrink Q v) *ᵥ (removeRow s v *ᵥ ξ) = removeRow s v *ᵥ ξ := by
  have he : removeRow s v *ᵥ ξ =
      wordPower (n-s.card) Q *ᵥ (removeRow s (Q *ᵥ v) *ᵥ ξ) := by
    calc
      _ = removeRow s v *ᵥ (wordPower n Q *ᵥ ξ) := by rw [hx]
      _ = _ := by rw [mulVec_mulVec,removeRow_tensor,show Qᴴ = Q from hq.isSelfAdjoint,
        ← mulVec_mulVec]
  rw [he,mulVec_mulVec,← wordPower_mul,shrink_mul hq,shrink_factor hq,
    wordPower_mul,← mulVec_mulVec,axis,removeRow_orthogonal rfl _ hr]

theorem SphereRule.kraus_active [Nonempty T] (F : SphereRule T n (3*R)) (drop : Bool)
    (hq : IsStarProjection Q) (hr : 0 < R) {a : Fin n} {ξ : Words n T → ℂ}
    (hx : BeforeCut a R ξ) (ha : wordPower n Q *ᵥ ξ = ξ)
    {s : Finset (Fin n)} (hs : s.card = R) (j : Fin F.size) :
    retained (n-s.card) R (if drop then shrink Q (F.sample j) else Q) *ᵥ
        (F.kraus s j *ᵥ ξ) = F.kraus s j *ᵥ ξ := by
  have hp : IsStarProjection (if drop then shrink Q (F.sample j) else Q) := by
    split
    · exact shrink_proj hq _
    · exact hq
  apply (retained_fixed _ _ hp _).mpr
  refine ⟨F.kraus_rows hx hr hs j,?_⟩
  have he : wordPower n Q *ᵥ (retireRoot T n R *ᵥ ξ) = retireRoot T n R *ᵥ ξ := by
    rw [mulVec_mulVec,← (retireRoot_tensor hr n Q).eq,← mulVec_mulVec,ha]
  rw [kraus,← mulVec_mulVec,rowMap,smul_mulVec,mulVec_smul]
  congr 1
  split
  · exact removeRow_shrink s hq _ he (by rw [hs]; exact (hx.norm hr).rows)
  · exact removeRow_active s hq _ he

end QuantumSwitch.Accuracy.Optimal.Shared
