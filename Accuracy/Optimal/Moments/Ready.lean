import Accuracy.Optimal.Moments.Shaded

/-! # Propagation of all test bounds through spectator operations -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

structure Ready (C : Couple k H) (ℓ b : ℝ) (v : X × H → ℂ) : Prop where
  norm : mag v ≤ 1
  initial : Initially (C.checks ℓ) v (Real.exp (b*k))

namespace Ready
variable {C : Couple k H} {v : X × H → ℂ}

theorem through (h : Ready C ℓ b v) (T : Op H Y X) (ht : Bound 1 T)
    (he : ∀ (s : Bool) (g : CMatrix (Data k)), T * liftOp X ((C.side s).act g) =
      liftOp Y ((C.side s).act g) * T) : Ready C ℓ b (T *ᵥ v) := by
  have hm (w : X × H → ℂ) : mag (T *ᵥ w) ≤ mag w := by
    exact (mag_bound w zero_le_one (by simpa using ht : Bound ((1:ℝ)^2) T)).trans_eq (one_mul _)
  refine ⟨(hm v).trans h.norm,?_⟩
  intro G hG
  have hg : T * (liftOp X G)ᴴ = (liftOp Y G)ᴴ * T := by
    rw [lift_adj,lift_adj]
    rcases hG with ⟨g,_,rfl⟩|⟨g,_,rfl⟩ <;> rw [WordAct.adj] <;> exact he _ _
  rw [Matrix.mulVec_mulVec,← hg,← Matrix.mulVec_mulVec]
  exact (hm _).trans (h.initial _ hG)

theorem spectator (h : Ready C ℓ b v) (B : Matrix Y X ℂ) (ht : Bound 1 B) :
    Ready C ℓ b (X := Y) (spect H B *ᵥ v) :=
  h.through _ ht.tensor_right (fun _ _ => spect_move _ _)

theorem prepared [NeZero k] (h : Ready C ℓ b v) (hl : 1 ≤ ℓ)
    (F : Probes k (C.alphabet hl)) (hf : F.test = C.checks ℓ)
    (hb : 0 ≤ b) (hm : 64*mixRate b*m ≤ k) {c e : Bit} (hne : c ≠ e) {z : ℂ}
    (hz : ‖z‖ ≤ 1/sizeScale k ℓ) :
    Prepared (C.alphabet hl) (C.balanced c e z) v k m (mixRate b)
      (reserve (C.balanced c e z) v m k) :=
  F.prepare (C.interference hl hne hz) hb hm (by rw [hf]; exact h.initial) h.norm

end Ready

set_option synthInstance.maxSize 1024

theorem Ready.shade {L : Layers} {u : Axes k} {v : Packed L k n X} {s : ℝ}
    (h : Ready (mix u L n) ℓ b v) (hs : s ≤ 0) :
    Ready (mix u L n) ℓ b (liftOp X
      ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n s) *ᵥ v) := by
  refine h.through _ (u.shade_bound hs n).tensor_left.tensor_left (fun r g => ?_)
  rw [← lift_mul,← lift_mul,(u.shade_intertwine L n s r g).eq]

theorem Ready.slot {C : Couple k H} {v : X × H → ℂ} {S : Slot k X Y}
    (h : Ready C ℓ b v) (hs : S.Isometric) (u : Axes k) :
    Ready C ℓ b (X := S.FrontReg) (S.selected u v) := by
  have hp : Bound 1 S.pre := by
    intro w
    rw [← energy_one (S.pre *ᵥ w),energy_pull,Matrix.mul_one,hs.1,energy_one,one_mul]
  exact (h.spectator (Y := S.FrontReg) _ hp).spectator (Y := S.FrontReg) _
    u.select_bound.tensor_right

end QuantumSwitch.Accuracy.Optimal.Moments
