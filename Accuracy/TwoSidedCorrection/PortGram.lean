import Accuracy.TwoSidedCorrection.PortLaw

/-!
# Full singular-value formula for the sender map

The spectral identity holds on the entire input, with value zero on
the complement. The norm of the missing receiver component follows by
subtracting the projected Gram matrix from the full one.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset Auxiliary Tracial
open Young hiding spectral
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {d n : ℕ}
  {w z : YoungDiagram → ℝ}

def sender (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w z : YoungDiagram → ℝ) :=
  senderMap (inverse T (n+1) w) (state T n z)

theorem sender_joint (h : Family (Fintype.card T) (n+1) w) {p : Edge}
    (hp : p ∈ edges (Fintype.card T) n w) :
    (sender T n w z)ᴴ * sender T n w z * joint T n p =
      ((singular (Fintype.card T) w z p : ℂ) ^ 2) • joint T n p := by
  obtain ⟨ν,i⟩ := p
  obtain ⟨hv,hi⟩ := mem_product.mp hp
  have hh := h ν hv
  obtain ⟨hn,hw⟩ := mem_occupied.mp hv
  have hm := mem_shapes.mpr (hh.shrink_size hn hi)
  rw [sender, inverse, state, joint, rowImage, sender_gram_image _ _ hv hm]
  have he := congrArg Complex.ofReal (singular_formula (z := z) Fintype.card_pos hw hh hn hi)
  push_cast at he
  rw [← he]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, eigenvalue, Int.cast_sub]
  congr 1
  ring

omit [Nonempty T] in
theorem sender_support :
    sender T n w z * ((1 : Matrix T T ℂ) ⊗ₖ supp T (n+1) w) = sender T n w z := by
  rw [sender, sender_factor, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, inverse_support]

theorem sender_square (h : Family (Fintype.card T) (n+1) w) :
    (sender T n w z)ᴴ * sender T n w z =
      functionOf T n w (fun p => singular (Fintype.card T) w z p ^ 2) 0 := by
  have hs := sender_support (T := T) (n := n) (w := w) (z := z)
  rw [← h.resolve] at hs
  conv_lhs => rhs; rw [← hs]
  rw [← Matrix.mul_assoc, Matrix.mul_sum, functionOf, extended_zero, spectral]
  refine sum_congr rfl fun p hp => ?_
  rw [sender_joint h hp, Complex.ofReal_pow]

theorem sender_projection (h : Family (Fintype.card T) (n+1) w) :
    (sender T n w z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) *
      Program.embed T (state T (n+1) w) =
      ((1 : Matrix (Label n T) (Label n T) ℂ) ⊗ₖ (supp T (n+1) w)ᵀ) * encoding (state T n z) := by
  rw [sender, sender_identity, inverse_state h]

theorem projected_gram (h : Family (Fintype.card T) (n+1) w) :
    let A := (sender T n w z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) *
      Program.embed T (state T (n+1) w)
    Aᴴ * A =
      (law (Fintype.card T) n w (fun p => singular (Fintype.card T) w z p ^ 2) : ℂ) •
        (1 : Matrix T T ℂ) := by
  intro A
  unfold A
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Program.embed T _)ᴴ, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, sender_square h, embed_mean, h.mean]

def loss (d n : ℕ) (w z : YoungDiagram → ℝ) : ℝ :=
  mass n z - law d n w (fun p => singular d w z p ^ 2)

theorem lost_gram (h : Family (Fintype.card T) (n+1) w) (hz : Family (Fintype.card T) n z) :
    let A := (sender T n w z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) *
      Program.embed T (state T (n+1) w)
    let Z := encoding (state T n z)
    (A - Z)ᴴ * (A - Z) = (loss (Fintype.card T) n w z : ℂ) • (1 : Matrix T T ℂ) := by
  intro A Z
  let Q := (1 : Matrix (Label n T) (Label n T) ℂ) ⊗ₖ (supp T (n+1) w)ᵀ
  have hQ : Qᴴ = Q := by
    have ht : ((supp T (n+1) w)ᵀ)ᴴ = ((supp T (n+1) w)ᴴ)ᵀ := rfl
    unfold Q
    rw [conjTranspose_kronecker, conjTranspose_one, ht, supp_adj]
  have hq : Q * Q = Q := by
    unfold Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, supp_square]
  have ha : A = Q * Z := sender_projection h
  have hr : Aᴴ * Z = Aᴴ * A := by
    rw [ha, conjTranspose_mul, hQ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hq]
  have hl : Zᴴ * A = Aᴴ * A := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hr
  have h₀ : (A - Z)ᴴ * (A - Z) = Zᴴ * Z - Aᴴ * A := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hr, hl]
    abel
  rw [h₀]
  unfold A Z
  rw [encoding_gram, Matrix.trace_mul_comm, state_norm hz, projected_gram h,
    loss, Complex.ofReal_sub, sub_smul]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
