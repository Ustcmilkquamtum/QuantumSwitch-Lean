import Accuracy.Optimal.Precision.Signed.Fresh
import Accuracy.Optimal.Shared.Blocks
import Accuracy.Optimal.Precision.RouteLocal
import Accuracy.Optimal.Precision.Transfer

/-! # From one oriented record to the full physical code -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable {G T : Type} [DecidableEq G] [DecidableEq T] [Fintype G] [Fintype T]

theorem blocks_pos {F : G → CMatrix T} (h : ∀ g, 0 ≤ F g) : 0 ≤ blocks F := by
  let B := blocks fun g => CFC.sqrt (F g)
  have he : Bᴴ * B = blocks F := by
    unfold B
    rw [blocks_adjoint,blocks_mul]
    congr 1
    funext g
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ (h g)]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).nonneg

theorem blocks_le {F : G → CMatrix T} {t : ℝ} (h : ∀ g, F g ≤ t • (1 : CMatrix T)) :
    blocks F ≤ t • (1 : CMatrix (G × T)) := by
  rw [← sub_nonneg]
  convert blocks_pos (F := fun g => t • (1 : CMatrix T) - F g)
    (fun g => sub_nonneg.mpr (h g)) using 1
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a = b <;> simp [blocks,Matrix.one_apply,hab]

def bill (G : Geometry k) (O : Angles k K) (H : CMatrix (Record k))
    (b : Tag K) (r c : Bit) : CMatrix (Fin k) :=
  (k:ℝ)⁻¹ • ∑ i, Matrix.of fun x y =>
    overlap (payloadA G O (b,r,c,x) i) (H *ᵥ payloadA G O (b,r,c,y) i)

theorem pull_code (G : Geometry k) (O : Angles k K) (H : CMatrix (Record k)) (V : Basis k) :
    pull (coreA G O V) (alter H (coreA G O V)) =
      blocks (fun b => blocks (fun r => blocks (bill G O H b r))) := by
  ext ⟨a,r,c,x⟩ ⟨b,t,d,y⟩
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl,alter_A]
  simp only [coreA,Sum.elim_inl,Sum.elim_inr,darkA,alter,Matrix.zero_apply,mul_zero,map_zero,
    Finset.sum_const_zero,add_zero,emission_pair,screen_pair _ _ _ (by decide : (0:Fin 4) ≠ 1)]
  by_cases ha : a = b
  · subst b
    by_cases hr : r = t
    · subst t
      by_cases hc : c = d
      · subst d
        simp [ite_mul,blocks,bill,Matrix.sum_apply,Complex.real_smul,after]
      · simp [hc,blocks]
    · simp [hr,blocks]
  · simp [ha,blocks]

theorem install_le [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
    (F : Frames k K) {H : CMatrix (Record k)} {t : ℝ}
    (h : ∀ (b : Tag K) (r c : Bit), bill G O H b r c ≤ t • (1 : CMatrix (Fin k))) :
    innerStep (T := Device k K) (boxA G O F) (changeRecord (effective H) (boxA G O F)) ≤
      t • (1 : CMatrix (Port k K)) := by
  rw [boxA,alter_install,install_pull,pull_code]
  have he := blocks_le fun b => blocks_le fun r => blocks_le (h b r)
  refine (Finset.sum_le_sum fun f _ => Iso.back_mono (retract f)
    (Iso.back_mono (twist F.T) he)).trans_eq ?_
  simp only [Iso.back,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,twist_iso,← Finset.smul_sum,
    retract_iso]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
