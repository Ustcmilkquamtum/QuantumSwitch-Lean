import Accuracy.Optimal.Precision.FlashNorm
import Accuracy.Optimal.Precision.InsertNorm

/-! # Active rows, the compensating projection and the reset -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace RowNorm

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    {a : ℝ} {A : I → Matrix Y X ℂ}

theorem scalar (h : RowNorm a A) (z : ℂ) :
    RowNorm (‖z‖^2*a) (fun i => z • A i) :=
  Bound.scalar h z

theorem remove [DecidableEq X] [DecidableEq Y] {P : Matrix Y X ℂ}
    (h : RowNorm a A) (hp : Pᴴ * P = 1) :
    RowNorm a (fun i => A i - P * (Pᴴ * A i)) := by
  have hw : (P * Pᴴ) * (P * Pᴴ) = P * Pᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul]
  have hg : Bound 1 (1 - P*Pᴴ) :=
    Bound.projection _ (by simp) (by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,hw,sub_self,sub_zero])
  simpa only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,one_mul] using!
    h.post hg (by norm_num)

theorem raw {V : I → Dark k K}
    (h : RowNorm a (fun i => Iso.expose (V i))) :
    RowNorm a (fun i => Iso.expose
      (Sum.elim (V i) (fun _ => 0) : Active k K)) := by
  apply h.of_gram
  intro i j
  rw [Iso.expose_gram,Iso.expose_gram,Fintype.sum_sum_type]
  simp

variable [NeZero k] [NeZero K]

theorem reset {M : I → Box k K} {B : I → Matrix (Raw k × Port k K) (Code k K) ℂ}
    (h : RowNorm a B) (ha : 0 ≤ a)
    (he : ∀ i (f : Reset k K) (x : Raw k × Port k K) (y : Port k K),
      M i (f,x.1) x.2 y = (B i * retract f) x y)
    :
    RowNorm a (fun i => Iso.expose (M i)) := by
  have hi : (Iso.expose (retract (k := k) (K := K)))ᴴ * Iso.expose (retract (k := k) (K := K)) = 1 := by
    rw [Iso.expose_gram,retract_iso]
  have h1 := (h.left (Z := Reset k K)).pre_iso ha hi
  let r : Env k K × Port k K ≃ Reset k K × (Raw k × Port k K) :=
    Equiv.prodAssoc _ _ _
  have hb : rowOf (fun i => Iso.expose (M i)) =
      Matrix.of fun x p => rowOf (fun i =>
        ((1 : CMatrix (Reset k K)) ⊗ₖ B i) * Iso.expose (retract (k := k) (K := K))) (r x) p := by
    ext ⟨⟨f,u⟩,x⟩ ⟨i,y⟩
    change M i (f,u) x y = (((1 : CMatrix (Reset k K)) ⊗ₖ B i) * Iso.expose (retract (k := k) (K := K)))
      (f,u,x) y
    rw [he i f (u,x) y]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Iso.expose,ite_mul,
      Finset.sum_ite_irrel]
  unfold RowNorm
  rw [hb]
  exact Bound.permute h1 (Equiv.refl _) r

theorem install_row {W : I → Active k K}
    (h : RowNorm a (fun i => Iso.expose (W i))) (ha : 0 ≤ a)
    {D : CMatrix (Code k K)} (hd : Dᴴ*D = 1) :
    RowNorm a (fun i => Iso.expose (install (W i) D)) := by
  apply (h.pre_iso ha hd).reset ha
  intro i f u y
  simp only [install,Matrix.mul_apply,Iso.expose,Matrix.of_apply]

end RowNorm

theorem raw_A_bound (G : Geometry k) (O : Angles k K) (V : Basis k)
    (c d : Bit) :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (flashA G O V c d i)) :=
  (flash_row (fun _ => 1) V 0 (joint_A G O) (every K) 1 c d).raw

theorem raw_B_bound (F : Frames k K) (a : Tag K → Prop) [DecidablePred a]
    (b c d : Bit) :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (flashB F (payloadB k K) a b c d i)) := by
  have hcoef : ‖coeff b‖^2 ≤ 1 := by
    unfold coeff
    split
    · simp
    · rw [bell_norm_sq]; norm_num
  have hh := (((flash_row F.T F.VB 2 (joint_B k K) a b c d).raw).scalar (coeff b)).mono
    (mul_le_of_le_one_left (by positivity) hcoef)
  refine Eq.mp ?_ hh
  congr 1
  funext i
  ext ⟨e,y⟩ x
  cases e <;> simp [Iso.expose,flashB]

namespace World

variable [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K) (F : Frames k K)
  (c d : Bit)

theorem fixedA_bound :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (fixedA G O F c d i)) := by
  let A := coreA G O F.VA
  have hi : (Iso.expose A)ᴴ * Iso.expose A = 1 := by
    rw [Iso.expose_gram]
    exact coreA_isometry _ _ _
  have hr := ((raw_A_bound G O F.VA c d).remove hi).pre_iso (by positivity) (twist_iso F.T)
  apply hr.reset (by positivity)
  intro i f u y
  rw [fixedA_eq, Pi.sub_apply,Matrix.sub_apply]
  have hp : (Iso.expose A)ᴴ * Iso.expose (flashA G O F.VA c d i) =
      boost 1 c d (energy G O c d i) := by
    rw [Iso.expose_gram]
    exact flashA_pull _ _ _ _ _ _
  rw [hp,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc (Iso.expose A)]
  simp only [install,A,Matrix.sub_apply,Matrix.mul_apply,Iso.expose,Matrix.of_apply]

theorem dark_bound :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (dB (B K) F c d i)) :=
  (raw_B_bound F (every K) 1 c d).install_row (by positivity) (D := 1) (by simp)

theorem link_row (a : Tag K) :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (dB (T a) F c d i)) :=
  (raw_B_bound F (fun t => t = a) 0 c d).install_row (by positivity) (D := 1) (by simp)

end World

end QuantumSwitch.Accuracy.Optimal.Precision
