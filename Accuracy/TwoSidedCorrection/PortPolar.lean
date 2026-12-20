import Accuracy.TwoSidedCorrection.PortGram
import QIT.States.Purification.GramFactorization

/-!
# Polar extension of the sender and exact norm identities

The selected support has at least d² ports, so the output of the sender
already has sufficient dimension to extend its partial isometry.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {T A B C R : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype R]
  [DecidableEq T] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq R]

omit [DecidableEq B] in
theorem norm_sq_of_gram [Nonempty A] {p : ℝ} {M : Matrix B A ℂ}
    (h : Mᴴ * M = (p : ℂ) • (1 : Matrix A A ℂ)) : ‖M‖ ^ 2 = p := by
  let _ : CStarAlgebra (Matrix A A ℂ) := {}
  obtain ⟨i⟩ : Nonempty A := inferInstance
  have hp : 0 ≤ p := by
    have ht := (posSemidef_conjTranspose_mul_self M).diag_nonneg (i := i)
    simpa [h] using ht
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, h, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]

omit [DecidableEq B] in
theorem gram_lift {M : Matrix A A ℂ} {N : Matrix B A ℂ}
    (hm : Mᴴ * M = Nᴴ * N) (hc : Fintype.card A ≤ Fintype.card B) :
    ∃ V : Matrix B A ℂ, Vᴴ * V = 1 ∧ V * M = N := by
  have ht : Mᵀ * Mᵀᴴ = Nᵀ * Nᵀᴴ := by
    have hh := congrArg Matrix.transpose hm
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at hh
    exact hh
  classical
  obtain ⟨V,hv⟩ := QIT.ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    Mᵀ Nᵀ ht hc
  refine ⟨V.matrix,V.isometry,?_⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    congrArg Matrix.transpose hv.symm

def applyTo (χ : Matrix A R ℂ) (M : Matrix B (T × A) ℂ) :=
  (M ⊗ₖ (1 : Matrix R R ℂ)) * Program.embed T χ

omit [Fintype B] [DecidableEq B] [DecidableEq A] in
theorem applyTo_sub (χ : Matrix A R ℂ) (M N : Matrix B (T × A) ℂ) :
    applyTo χ (M - N) = applyTo χ M - applyTo χ N := by
  rw [applyTo, applyTo, applyTo, ← Matrix.sub_mul]
  congr 1
  ext x y
  simp [sub_mul]

omit [Fintype B] [DecidableEq B] [DecidableEq A] in
theorem applyTo_scale (χ : Matrix A R ℂ) (M : Matrix B (T × A) ℂ) (a : ℂ) :
    applyTo χ (a • M) = a • applyTo χ M := by
  rw [applyTo, applyTo, Matrix.smul_kronecker, Matrix.smul_mul]

omit [Fintype C] [DecidableEq C] [DecidableEq B] [DecidableEq A] in
theorem applyTo_mul (χ : Matrix A R ℂ) (F : Matrix C B ℂ) (M : Matrix B (T × A) ℂ) :
    applyTo χ (F * M) = (F ⊗ₖ (1 : Matrix R R ℂ)) * applyTo χ M := by
  rw [applyTo, applyTo, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [DecidableEq A] in
theorem applyTo_gram (χ : Matrix A R ℂ) (M : Matrix B (T × A) ℂ) :
    (applyTo χ M)ᴴ * applyTo χ M = meanBlocks (χ * χᴴ) (block (Mᴴ * M)) := by
  rw [applyTo, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Program.embed T _)ᴴ, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, embed_mean]

variable [Nonempty T] {n : ℕ} {w z : YoungDiagram → ℝ}

omit [Nonempty T] [DecidableEq T] in
theorem label_size (hn : Fintype.card T ^ 2 ≤ n+1) :
    Fintype.card (T × Words (n+1) T) ≤ Fintype.card (Label n T) := by
  simpa [Words, Label, Fintype.card_fun, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
    Nat.mul_le_mul_right (Fintype.card T ^ n) hn

theorem polar (h : Family (Fintype.card T) (n+1) w) (hn : Fintype.card T ^ 2 ≤ n+1)
    (z : YoungDiagram → ℝ) :
    ∃ F : Matrix (Label n T) (T × Words (n+1) T) ℂ, Fᴴ * F = 1 ∧
      F * functionOf T n w (singular (Fintype.card T) w z) 0 = sender T n w z := by
  apply gram_lift _ (label_size hn)
  rw [sender_square h, functionOf, functionOf, h.system.extended_adj, ← pow_two,
    h.system.extended_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]

omit [DecidableEq B] in
theorem function_norm_sq (h : Family (Fintype.card T) (n+1) w)
    {F : Matrix B (T × Words (n+1) T) ℂ} (hf : Fᴴ * F = 1) (f : Edge → ℝ) (r : ℝ) :
    ‖applyTo (state T (n+1) w) (F * functionOf T n w f r)‖ ^ 2 =
      law (Fintype.card T) n w (fun p => f p ^ 2) := by
  apply norm_sq_of_gram
  rw [applyTo_gram, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hf, Matrix.one_mul,
    functionOf, h.system.extended_adj, ← pow_two, h.system.extended_pow]
  exact h.mean _ _

theorem missing_norm_sq (h : Family (Fintype.card T) (n+1) w)
    (hz : Family (Fintype.card T) n z) :
    ‖applyTo (state T (n+1) w) (sender T n w z) - encoding (state T n z)‖ ^ 2 =
      loss (Fintype.card T) n w z :=
  norm_sq_of_gram (lost_gram h hz)

theorem encoding_norm_sq (hz : Family (Fintype.card T) n z) :
    ‖encoding (state T n z)‖ ^ 2 = mass n z := by
  apply norm_sq_of_gram
  rw [encoding_gram, Matrix.trace_mul_comm, state_norm hz]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
