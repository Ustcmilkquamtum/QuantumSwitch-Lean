import QuantumSwitch.Haar.Dual.Dimension

/-!
# Schur orthogonality in tensor power coordinates

The matrix basis includes the Specht multiplicity. Thus an equivariant
coefficient picks up the ratio f_mu / h_mu instead of 1 / h_mu.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {n : ℕ} {μ : YoungDiagram}

def rebuild (W : CMatrix A → CMatrix A) (N : CMatrix A) : CMatrix A :=
  Matrix.of fun i j => ∑ l, (W (Matrix.single j l 1) * N) i l

theorem rebuild_apply (W : CMatrix A → CMatrix A) (N : CMatrix A) (i j : A) :
    rebuild W N i j = ∑ l, (W (Matrix.single j l 1) * N) i l := rfl

theorem rebuild_add (W : CMatrix A → CMatrix A) (M N : CMatrix A) :
    rebuild W (M + N) = rebuild W M + rebuild W N := by
  ext
  simp only [rebuild_apply, Matrix.mul_add, Matrix.add_apply, sum_add_distrib]

theorem rebuild_sum {I : Type} (s : Finset I) (W : CMatrix A → CMatrix A)
    (M : I → CMatrix A) :
    rebuild W (∑ i ∈ s, M i) = ∑ i ∈ s, rebuild W (M i) := by
  ext
  simp only [rebuild_apply, Matrix.mul_sum, Matrix.sum_apply]
  exact sum_comm

theorem rebuild_left (W : CMatrix A → CMatrix A) (M N : CMatrix A) (i j : A) :
    (M * rebuild W N) i j = ∑ l, (M * W (Matrix.single j l 1) * N) i l := by
  simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, rebuild_apply, Finset.mul_sum]
  exact sum_comm

theorem rebuild_commuting (W : CMatrix A → CMatrix A) (M : CMatrix A)
    (hc : ∀ X, Commute M (W X)) :
    rebuild W M = M * rebuild W 1 := by
  ext i j
  rw [rebuild_left, rebuild_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_one, (hc _).eq]

def weight (T : Type) [Fintype T] (μ : YoungDiagram) : ℝ :=
  (specht μ : ℝ) / weyl (Fintype.card T) μ

theorem weight_nonneg (T : Type) [Fintype T] (μ : YoungDiagram) :
    0 ≤ weight T μ := by unfold weight; positivity

theorem mean_commute {M : CMatrix (Words n T)}
    (hc : ∀ g, Commute M (wires T n g)) {B : CMatrix (Words n T)}
    (hb : B ∈ Yoshida.algebra (Yoshida.permutations T n)) : Commute M B := by
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact hc g
  | zero => exact Commute.zero_right _
  | add x y _ _ ih jh => exact ih.add_right jh
  | smul a x _ ih => exact ih.smul_right a

variable [Nonempty T]

def kernelMean (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ) :
    CMatrix (Words n T) := rebuild Yoshida.mean 1

theorem kernel_gram :
    cycle T n * kernelMean T n = (n.factorial : ℂ) • (1 : CMatrix _) := by
  ext i j
  rw [kernelMean, rebuild_left]
  simp only [Matrix.mul_one, cycle_mean, analyze, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul]
  rw [sum_comm]
  have he (g : Perm (Fin n)) :
      (∑ l, (wires T n g)ᴴ l j * wires T n g i l) = (1 : CMatrix (Words n T)) i j := by
    simp_rw [mul_comm ((wires T n g)ᴴ _ _)]
    rw [← Matrix.mul_apply, wires_unitary, ← map_mul, mul_inv_cancel, map_one]
  simp only [he, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

theorem kernel_scalar (hμ : μ.card = n) :
    schur T n μ * kernelMean T n = (weight T μ : ℂ) • schur T n μ := by
  by_cases hd : μ.colLen 0 ≤ Fintype.card T
  · have he : Commute (schur T n μ) (cycle T n) := by
      unfold Commute SemiconjBy cycle
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        fun g => (schur_perm T n μ g).eq]
    have h := congrArg (schur T n μ * ·) (kernel_gram (T := T) (n := n))
    rw [← Matrix.mul_assoc, he.eq, cycle_scalar T hμ, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one] at h
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr (product_pos hd).ne')
    dsimp only
    rw [h, smul_smul, weight, ← gram_factor hμ hd, Complex.ofReal_div,
      Complex.ofReal_natCast, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (product_pos hd).ne')]
  rw [height_zero (T := T) hμ (lt_of_not_ge hd), Matrix.zero_mul, smul_zero]

theorem ordinary (M : CMatrix (Words n T)) (hμ : μ.card = n)
    (hc : ∀ g, Commute M (wires T n g)) (hs : M * schur T n μ = M) :
    rebuild Yoshida.mean M = (weight T μ : ℂ) • M := by
  rw [rebuild_commuting _ _ (fun X => mean_commute hc (Yoshida.mean_in_algebra X))]
  change M * kernelMean T n = _
  calc
    _ = (M * schur T n μ) * kernelMean T n := by rw [hs]
    _ = _ := by rw [Matrix.mul_assoc, kernel_scalar hμ, Matrix.mul_smul, hs]

end QuantumSwitch.Haar.Dual
