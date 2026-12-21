import Accuracy.Optimal.Moments.Mixed
import Accuracy.Optimal.Moments.Levels
import Accuracy.Optimal.Moments.Forwards

/-! # Norm estimate for arbitrary mixed products -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {v : X × H → ℂ} {D W : ℝ}

structure Prepared (A : Alphabet H) (P : CMatrix H) (v : X × H → ℂ) (k m : ℕ) (D W : ℝ) : Prop where
  op : Interference A k P
  large : 1 ≤ D
  small : 64*D*m ≤ k
  nn : 0 ≤ W
  level : ∀ p, p ≤ m+m → Level A P v k m D W p

theorem Probes.prepare [NeZero k] (F : Probes k A) (h : Interference A k P)
    (ha : 0 ≤ a) (hm : 64*mixRate a*m ≤ k) (hi : Initially F.test v (Real.exp (a*k)))
    (hv : mag v ≤ 1) :
    Prepared A P v k m (mixRate a) (reserve P v m k) :=
  ⟨h,mixRate_ge ha,hm,reserve_nn _ _ _ _,F.level h ha hm hi hv⟩

namespace Prepared

theorem flow (h : Prepared A P v k m D W) {T : Op H Y Z} {R : Op H Z X}
    (hT : Mixed A P D n a T) (hR : Product A p b R) (j : ℕ) (hn : p + j + n ≤ m) :
    mag (T *ᵥ R *ᵥ orbit P v j) ≤ a*b*(forward k D p n * W) := by
  have hd := zero_le_one.trans h.large
  have hw := h.nn
  induction hT generalizing j p b with
  | id =>
    rw [Matrix.one_mulVec,one_mul]
    exact ((h.level p (by omega) j (Or.inr (by omega))).apply hR).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (radius_forward hd) hw) hR.pos)
  | @power Z n a T ht ih =>
    have h₁ := ih hR (j+1) (by omega)
    have h₂ := ih (h.op.push hR) j (by omega)
    have he : (T * liftOp Z P) *ᵥ R *ᵥ orbit P v j =
        (T *ᵥ R *ᵥ orbit P v (j+1)) + (T *ᵥ bracket P R *ᵥ orbit P v j) := by
      rw [bracket,Matrix.sub_mulVec,Matrix.mulVec_sub,← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,orbit_succ]
      abel
    rw [he]
    have hh := forward_step (n := p) h.large h.small (by omega : n ≤ m+m)
    exact (mag_add _ _).trans ((add_le_add h₁ h₂).trans
      (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hh hw) (mul_nonneg (ht.nn hd) hR.pos))))
  | @letter Z U n a c T S ht hs ih =>
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec (M := S)]
    have hi := ih (hs.mul hR) j (by omega)
    rw [Nat.add_comm 1 p] at hi
    have hh := (forward_next (n := p) h.large h.small (by omega : n ≤ m+m)).trans
      (mul_le_mul_of_nonneg_left (forward_mono hd) (by positivity))
    exact hi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hw)
      (mul_nonneg (ht.nn hd) (mul_nonneg hs.pos hR.pos))).trans_eq (by ring))
  | add _ _ ih ig =>
    rw [Matrix.add_mulVec,add_mul,add_mul]
    exact (mag_add _ _).trans (add_le_add (ih hR j hn) (ig hR j hn))
  | pay _ he ih =>
    exact (ih hR j hn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hR.pos)
      (mul_nonneg (forward_nn hd) hw))

theorem mixed (h : Prepared A P v k m D W) {T : Op H Y X}
    (hT : Mixed A P D n a T) (hn : n ≤ m) : mag (T *ᵥ v) ≤ a*W := by
  have ht := h.flow hT (Product.id X) 0 (by omega)
  simpa [forward,slope] using ht

end Prepared

end QuantumSwitch.Accuracy.Optimal.Moments
