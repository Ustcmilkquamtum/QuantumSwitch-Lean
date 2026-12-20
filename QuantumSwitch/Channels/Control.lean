import QuantumSwitch.Channels.Wires

/-!
# A coherent uniform superposition of known isometries

This construction is used only with classically specified operations.
The controlled family may include repeated elements. The reference
register of a Stinespring isometry remains available until the final trace.
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

variable {G A B : Type} [Fintype G]

def uniformAmp (G : Type) [Fintype G] : ℂ := ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹

theorem uniformAmp_square (G : Type) [Fintype G] :
    uniformAmp G * star (uniformAmp G) = (Fintype.card G : ℂ)⁻¹ := by
  have h : star (uniformAmp G) = uniformAmp G := by
    simp only [uniformAmp, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [h, ← sq, uniformAmp, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

/-- Stack a family of operators in coherent, orthogonal branches. -/
def coherent (K : G → Matrix B A ℂ) : Matrix (G × B) A ℂ :=
  Matrix.of fun gb x => uniformAmp G * K gb.1 gb.2 x

@[simp] theorem coherent_entry (K : G → Matrix B A ℂ) (g : G) (b : B) (a : A) :
    coherent K (g,b) a = uniformAmp G * K g b a := rfl

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem coherent_sandwich (K : G → Matrix B A ℂ) (X : CMatrix A)
    (g h : G) (i j : B) :
    (coherent K * X * (coherent K)ᴴ) (g,i) (h,j) =
      (Fintype.card G : ℂ)⁻¹ * (K g * X * (K h)ᴴ) i j := by
  rw [← uniformAmp_square]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coherent_entry, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty G] [DecidableEq G]

def coherentIso (K : G → ReferenceIsometry A B) : ReferenceIsometry A (G × B) where
  matrix := coherent (fun g => (K g).matrix)
  isometry := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have he (g : G) :
        (∑ b, (coherent (fun g => (K g).matrix))ᴴ i (g,b) *
          coherent (fun g => (K g).matrix) (g,b) j) =
          (Fintype.card G : ℂ)⁻¹ * (1 : CMatrix A) i j := by
      rw [← (K g).isometry, Matrix.mul_apply, ← uniformAmp_square, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.conjTranspose_apply, coherent_entry, star_mul]
      ring
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Entries of the complementary channel are the overlaps of branch outputs. -/
theorem coherent_output (K : G → ReferenceIsometry A B) (X : CMatrix A) (g h : G) :
    (coherentIso K).outputChannel.map X g h =
      (Fintype.card G : ℂ)⁻¹ * ((K g).matrix * X * (K h).matrixᴴ).trace := by
  rw [ReferenceIsometry.outputChannel_map]
  change (∑ i, (coherent (fun g => (K g).matrix) * X *
    (coherent (fun g => (K g).matrix))ᴴ) (g,i) (h,i)) = _
  rw [Matrix.trace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => coherent_sandwich _ _ _ _ _ _

end

end QuantumSwitch.Wires
