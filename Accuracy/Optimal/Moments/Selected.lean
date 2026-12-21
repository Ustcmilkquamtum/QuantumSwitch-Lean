import Accuracy.Optimal.Moments.Variation
import Accuracy.Optimal.Moments.Premium

/-! # Restricting the selected increments before expansion -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

section
variable {I : Type} [Fintype I] [DecidableEq I] {B Q J K : CMatrix I}

structure Supported (Q K : CMatrix I) : Prop where
  left : Q*K = K
  right : K*Q = K

theorem Supported.add {S : CMatrix I} (h : Supported Q K) (g : Supported Q S) :
    Supported Q (K+S) :=
  ⟨by rw [mul_add,h.left,g.left],by rw [add_mul,h.right,g.right]⟩

omit [DecidableEq I] in
theorem Supported.mul_left (h : Supported Q K) (hb : Commute Q B) : Supported Q (B*K) :=
  ⟨by rw [← mul_assoc,hb.eq,mul_assoc,h.left],by rw [mul_assoc,h.right]⟩

omit [DecidableEq I] in
theorem Supported.mul_right (h : Supported Q K) (hb : Commute Q B) : Supported Q (K*B) :=
  ⟨by rw [← mul_assoc,h.left],by rw [mul_assoc,← hb.eq,← mul_assoc,h.right]⟩

omit [DecidableEq I] in
theorem Supported.comm (h : Supported Q K) : Commute Q K := h.left.trans h.right.symm

theorem Supported.delta (h : Supported Q K) (hb : Commute Q B) (l : ℕ) :
    Supported Q (deltaPow B K l) := by
  induction l with
  | zero => simp only [deltaPow,pow_zero,sub_self]; exact ⟨mul_zero _,zero_mul _⟩
  | succ l ih =>
    rw [delta_succ]
    exact (ih.mul_right (hb.add_right h.comm)).add (h.mul_left (hb.pow_right l))

omit [DecidableEq I] in
theorem Supported.project (h : Supported Q K) (hq : Qᴴ = Q) : Qᴴ*K*Q = K := by
  rw [hq,h.left,h.right]

omit [DecidableEq I] in
theorem energy_sub (A B : CMatrix I) (w : I → ℂ) :
    energy (A-B) w = energy A w - energy B w := by
  simp only [energy,Matrix.sub_mulVec,overlap_sub_right,Complex.sub_re]

theorem selected_pow (h : Supported Q K) (hq : Qᴴ = Q)
    (hb : Commute Q B) (w : I → ℂ) (l : ℕ) :
    energy ((B+K)^l) w = energy (B^l) w + energy ((B+K)^l) (Q *ᵥ w) -
      energy (B^l) (Q *ᵥ w) := by
  have he := energy_pull (deltaPow B K l) Q w
  rw [(h.delta hb l).project hq,deltaPow,energy_sub,energy_sub] at he
  linarith only [he]

theorem even_energy (h : Bᴴ = B) (w : I → ℂ) (m : ℕ) :
    energy (B^(m+m)) w = weight (B^m *ᵥ w) := by
  rw [pow_add,← energy_gram,Matrix.conjTranspose_pow,h]

end

theorem spect_isometric (L : Matrix Y X ℂ) (h : Lᴴ * L = 1) :
    (spect H L)ᴴ * spect H L = 1 := by
  rw [spect_adj,← spect_mul,h,spect_one]

theorem spect_energy (P : CMatrix H) (L : Matrix Y X ℂ) (h : Lᴴ * L = 1)
    (w : X × H → ℂ) (l : ℕ) :
    energy (liftOp Y P ^ l) (spect H L *ᵥ w) = energy (liftOp X P ^ l) w := by
  rw [energy_pull,Matrix.mul_assoc,← spect_move_pow,← Matrix.mul_assoc,spect_isometric _ h,
    Matrix.one_mul]

end QuantumSwitch.Accuracy.Optimal.Moments
