import Accuracy.Optimal.Shared.Calibration.Resolvent

/-! # Product estimates in operator and Hilbert--Schmidt norms -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
  {Ω : Set (Orient T n)} {f g : Orient T n → CMatrix T} {b d : ℝ}

structure Control (Ω : Set (Orient T n)) (f : Orient T n → CMatrix T) (b : ℝ) : Prop where
  pos : 0 ≤ b
  op : ∀ p ∈ Ω, ‖f p‖ ≤ b
  lip : ∀ p ∈ Ω, ∀ q ∈ Ω, hs (f p - f q) ≤ b * gap p q

theorem Control.mono (hf : Control Ω f b) (hd : b ≤ d) : Control Ω f d :=
  ⟨hf.pos.trans hd,fun p hp => (hf.op p hp).trans hd,
    fun p hp q hq => (hf.lip p hp q hq).trans
      (mul_le_mul_of_nonneg_right hd dist_nonneg)⟩

theorem Control.add (hf : Control Ω f b) (hg : Control Ω g d) :
    Control Ω (fun p => f p + g p) (b+d) := by
  refine ⟨add_nonneg hf.pos hg.pos,fun p hp => (norm_add_le _ _).trans
    (add_le_add (hf.op p hp) (hg.op p hp)),?_⟩
  intro p hp q hq
  rw [add_sub_add_comm,add_mul]
  exact (hs_triangle _ _).trans (add_le_add (hf.lip p hp q hq) (hg.lip p hp q hq))

theorem Control.mul (hf : Control Ω f b) (hg : Control Ω g d) :
    Control Ω (fun p => f p * g p) (2*b*d) := by
  have hb := hf.pos
  have hd := hg.pos
  refine ⟨by positivity,fun p hp => (norm_mul_le _ _).trans ?_,?_⟩
  · refine (mul_le_mul (hf.op p hp) (hg.op p hp) (norm_nonneg _) hb).trans ?_
    nlinarith
  intro p hp q hq
  rw [show f p*g p-f q*g q = (f p-f q)*g p + f q*(g p-g q) by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  refine (hs_triangle _ _).trans ((add_le_add
    ((hs_mul_right _ _).trans (mul_le_mul (hf.lip p hp q hq) (hg.op p hp)
      (norm_nonneg _) (mul_nonneg hb dist_nonneg)))
    ((hs_mul_left _ _).trans (mul_le_mul (hf.op q hq) (hg.lip p hp q hq)
      (hs_nonneg _) hb))).trans_eq ?_)
  ring

theorem Control.adjoint (hf : Control Ω f b) : Control Ω (fun p => (f p)ᴴ) b := by
  refine ⟨hf.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact hf.op p hp
  rw [← conjTranspose_sub,hs_adjoint]
  exact hf.lip p hp q hq

theorem Control.constant {A : CMatrix T} (h : ‖A‖ ≤ b) : Control Ω (fun _ => A) b := by
  have hb := (norm_nonneg _).trans h
  refine ⟨hb,fun _ _ => h,fun p _ q _ => ?_⟩
  rw [sub_self,hs,map_zero,norm_zero]
  exact mul_nonneg hb dist_nonneg

theorem Control.rotation [Nonempty T] (i : Fin n) :
    Control Ω (fun p => (p i).val) 1 :=
  ⟨zero_le_one,fun _ _ => rotation_norm _,fun p _ q _ => by
    rw [one_mul]; exact gap_component p q i⟩

theorem Control.frame [Nonempty T] [NeZero n] {A : Fin n → CMatrix T} (hb : 0 ≤ b)
    (h : ∀ i, ‖A i‖ ≤ b) : Control Ω (fun p => Calibration.frame p A) (2*b) := by
  refine ⟨by positivity,fun p _ => (frame_norm p A h).trans (by linarith),
    fun p _ q _ => frame_gap p q A hb h⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
