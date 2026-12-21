import Accuracy.Optimal.Moments.Endpoint
import Accuracy.Optimal.Moments.Barrier
import Accuracy.Optimal.Moments.PureFinite

/-! # Moving powers between the two sides of a quadratic form -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {v : X × H → ℂ} {D W : ℝ} {T : Op H X X}

def Level (A : Alphabet H) (P : CMatrix H) (v : X × H → ℂ) (k m : ℕ) (D W : ℝ) (n : ℕ) :=
  ∀ j : ℕ, j = 0 ∨ n+j ≤ m → Pure A (orbit P v j) n (radius k D n * W)

theorem Interference.shift (h : Interference A k P) (T : Op H X X) (v w : X × H → ℂ) :
    ‖overlap w (T *ᵥ liftOp X P *ᵥ v)‖ ≤
      ‖overlap (liftOp X P *ᵥ w) (T *ᵥ v)‖ + ‖overlap w (bracket P T *ᵥ v)‖ := by
  have he : overlap w (T *ᵥ liftOp X P *ᵥ v) =
      overlap (liftOp X P *ᵥ w) (T *ᵥ v) - overlap w (bracket P T *ᵥ v) := by
    rw [bracket,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      overlap_sub_right,adjoint_pair _ w (T *ᵥ v),lift_adj,h.symm]
    abel
  rw [he]
  exact norm_sub_le _ _

theorem Interference.moving (h : Interference A k P)
    (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hw : reserve P v m k ≤ W)
    (ih : ∀ r : ℕ, p < r → r ≤ m+m → Level A P v k m D W r)
    (j l s : ℕ) (hT : Product A n a T) (hp : p < n)
    (hl : l+s ≤ m) (hs : s ≤ n) (hj : n+j ≤ m+s) :
    ‖overlap (orbit P v l) (T *ᵥ orbit P v j)‖ ≤ a * bulk k D n s * W^2 := by
  have hd' := zero_le_one.trans hd
  have hw' := (reserve_nn _ _ _ _).trans hw
  induction j generalizing l s n a T with
  | zero =>
    have he := (ih n hp (by omega) 0 (Or.inl rfl)).apply hT
    have hc := bulk_mono (n := n) (k := k) hd' (Nat.zero_le s)
    have hg := (h.orbit_bound v (show l ≤ m by omega)).trans hw
    refine (mag_overlap _ _).trans ((mul_le_mul hg he (mag_nn _) hw').trans ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc hw') hT.pos) hw').trans_eq (by ring)
  | succ j ind =>
    cases s with
    | zero =>
      have he := (ih n hp (by omega) (j+1) (Or.inr (by omega))).apply hT
      have hg := (h.orbit_bound v (show l ≤ m by omega)).trans hw
      refine (mag_overlap _ _).trans ((mul_le_mul hg he (mag_nn _) hw').trans_eq ?_)
      unfold radius
      ring
    | succ s =>
      have h₁ := ind (l+1) s hT hp (by omega) (by omega) (by omega)
      have h₂ := ind l (s+1) (h.push hT) (by omega) hl (by omega) (by omega)
      rw [orbit_succ _ _ l] at h₁
      rw [orbit_succ _ _ j]
      refine (h.shift T _ _).trans ((add_le_add h₁ h₂).trans ?_)
      have he := bulk_step hd hm (by omega : n ≤ m+m) hs
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hT.pos) (sq_nonneg W))

end QuantumSwitch.Accuracy.Optimal.Moments
