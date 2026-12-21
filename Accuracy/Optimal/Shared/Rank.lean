import Accuracy.Optimal.Shared.Route

/-! # Dimension accounting for the active projection -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T]

theorem rank_of_isometry {U : Type} [Fintype U] [DecidableEq U] {P : CMatrix T}
    {J : Matrix T U ℂ} (hi : Jᴴ * J = 1) (hp : J * Jᴴ = P) :
    P.rank = Fintype.card U := by
  apply le_antisymm
  · rw [← hp]
    exact (Matrix.rank_mul_le_left _ _).trans J.rank_le_card_width
  have h : Jᴴ * P * J = 1 := by
    rw [← hp,← Matrix.mul_assoc,hi,Matrix.one_mul,hi]
  have he := (Matrix.rank_mul_le_left (Jᴴ * P) J).trans (Matrix.rank_mul_le_right Jᴴ P)
  rwa [h,Matrix.rank_one] at he

theorem rank_sum_le (A B : CMatrix T) : (A+B).rank ≤ A.rank+B.rank := by
  have h : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,(Matrix.add_mulVec A B v).symm⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem axis_rank (v : T → ℂ) : (axis v).rank ≤ 1 := by
  have he : axis v = vecMulVec ((lengthSq v)⁻¹ • v) (star v) := by
    ext i j
    simp only [axis,ray,Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_mul_assoc]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

variable [DecidableEq T]

theorem shrink_rank (Q : CMatrix T) (v : T → ℂ) :
    (1 - shrink Q v).rank ≤ (1-Q).rank + 1 := by
  rw [shrink,show (1 : CMatrix T) - (Q - axis (Q *ᵥ v)) =
    1 - Q + axis (Q *ᵥ v) by abel]
  exact (rank_sum_le _ _).trans (Nat.add_le_add_left (axis_rank _) _)

namespace SphereRule

variable [Nonempty T] {n R : ℕ} (F : SphereRule T (n+1) (3*R))

theorem nextQ_rank (Q : CMatrix T) (o : F.Outcome) :
    (1 - F.nextQ true Q o).rank ≤ (1-Q).rank + o.isSome.toNat := by
  rcases o with _|⟨s,j⟩
  · exact le_rfl
  · exact shrink_rank Q (F.sample j)

theorem route_rank (Q : CMatrix T) (r : F.Route) :
    (1 - F.routeQ Q r).rank * R + F.routeLen r ≤
      (1-Q).rank * R + n+1 := by
  cases r with
  | helper o =>
    have h := Nat.mul_le_mul_right R (F.nextQ_rank Q o)
    have he := F.nextLen_count o
    rw [Nat.add_mul] at h
    change (1 - F.nextQ true Q o).rank * R + F.nextLen o ≤ _
    cases ho : o.isSome <;> simp [ho] at h he <;> omega
  | _ => simp [routeQ,routeLen]

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
