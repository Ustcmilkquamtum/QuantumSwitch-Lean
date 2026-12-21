import Accuracy.Optimal.Moments.Transport

/-! # Moving a positive test to the initial state -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {T : Op H Y X} {R : Op H Z Y}

def Fits (F : CMatrix H → Prop) (v : X × H → ℂ) (B : ℝ) :=
  ∀ G : CMatrix H, F G → energy (liftOp X G) v ≤ B

def Satisfies (k : ℕ) (F : CMatrix H → Prop) (a : ℝ) (T : Op H Y X) :=
  ∀ {j : ℕ} {B : ℝ} {v : X × H → ℂ}, k ≤ j → Fits F v B →
    weight (T *ᵥ v) ≤ (32*(j:ℝ)/k*a)^2 * (weight v + Real.exp (64*k-j)*B)

structure Probes (k : ℕ) (A : Alphabet H) where
  test : CMatrix H → Prop
  one : test 1
  slide : ∀ G, test G → ∃ J, Change A J G
  bound : ∀ {X Y : Register} {a : ℝ} {T : Op H Y X}, A.atom a T →
    Satisfies k test a T ∨ Satisfies k test a Tᴴ
  crude : ∃ M : ℝ, 1 ≤ M ∧ ∀ {X Y : Register} {a : ℝ} {T : Op H Y X}, A.atom a T →
    Bound ((a*M)^2) T

def Initially (F : CMatrix H → Prop) (v : X × H → ℂ) (B : ℝ) :=
  ∀ G : CMatrix H, F G → mag ((liftOp X G)ᴴ *ᵥ v) ≤ B

structure Pure (A : Alphabet H) (v : X × H → ℂ) (p : ℕ) (B : ℝ) : Prop where
  apply : ∀ {Y : Register} {a : ℝ} {T : Op H Y X}, Product A p a T → mag (T *ᵥ v) ≤ a * B

theorem Fits.start {v : X × H → ℂ} {B : ℝ} {F : CMatrix H → Prop} (h : Fits F v B)
    (h₁ : F 1) : weight v ≤ B := by
  simpa only [lift_one,energy_one] using h 1 h₁

omit [DecidableEq H] in
theorem Satisfies.mag_le {F : CMatrix H → Prop} (h : Satisfies k F a T)
    {j : ℕ} {v : X × H → ℂ} {B s : ℝ} (hj : k ≤ j) (ha : 0 ≤ a) (hv : Fits F v B)
    (hs : 0 ≤ s) (he : Real.exp (64*k-j)*B ≤ s^2) :
    mag (T *ᵥ v) ≤ (32*(j:ℝ)/k*a)*(mag v+s) := by
  have hv' := mag_nn v
  apply Moments.mag_le _ (by positivity)
  rw [mul_pow]
  apply (h hj hv).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mag_sq]
  nlinarith

theorem Probes.envelope (P : Probes k A) {v : X × H → ℂ} {M B : ℝ}
    (hb : 0 ≤ B) (hi : Initially P.test v B) (hu : Pure A v (p+p) M)
    (hT : Product A n a T) (hn : n ≤ p) :
    Fits P.test (T *ᵥ v) (a^2*(B*(1024^p*M))) := by
  intro G hG
  obtain ⟨J,hJ⟩ := P.slide G hG
  have hh := hT.extend hn
  have h := hu.apply ((hJ.product hh.adj).mul hh)
  have he : overlap (T *ᵥ v) (liftOp Y G *ᵥ T *ᵥ v) =
      overlap ((liftOp X G)ᴴ *ᵥ v) ((moveThrough J G Tᴴ * T) *ᵥ v) := by
    rw [← adjoint_pair,moveThrough]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec (M := liftOp X G),← lift_mul,hJ.right,lift_one,Matrix.one_mulVec]
    rw [adjoint_pair Tᴴ,Matrix.conjTranspose_conjTranspose]
  rw [energy,he]
  refine (Complex.re_le_norm _).trans ((mag_overlap _ _).trans ?_)
  exact (mul_le_mul (hi G hG) h (mag_nn _) hb).trans_eq (by ring)

end QuantumSwitch.Accuracy.Optimal.Moments
