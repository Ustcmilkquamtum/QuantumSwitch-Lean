import Accuracy.Score.Metrics

/-! # Tensor powers and one-site insertions of positive metrics -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A B C : Type} {n : ℕ}

theorem power_mul [Fintype B] (n : ℕ) (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    power n M * power n N = power n (M * N) :=
  Words.tensor_mul _ _

theorem power_adjoint (n : ℕ) (M : Matrix A B ℂ) :
    (power n M)ᴴ = power n Mᴴ :=
  Words.tensor_adjoint _

theorem power_transpose (n : ℕ) (M : Matrix A B ℂ) :
    (power n M)ᵀ = power n Mᵀ := by ext; rfl

theorem power_one [DecidableEq A] (n : ℕ) : power n (1 : CMatrix A) = 1 :=
  Words.tensor_one _ _

theorem power_entry (n : ℕ) (M : Matrix A B ℂ) (a : Words n A) (b : Words n B) :
    power n M a b = ∏ i, M (a i) (b i) := rfl

theorem site_self (M : Matrix A B ℂ) (t : Fin n) : site M M t = power n M := by
  simp [site, power]

theorem site_add (M N P : Matrix A B ℂ) (t : Fin n) :
    site M (N+P) t = site M N t + site M P t := by
  ext i j
  rw [site_entry, Matrix.add_apply, Matrix.add_apply, site_entry, site_entry, add_mul]

theorem site_sub (M N P : Matrix A B ℂ) (t : Fin n) :
    site M (N-P) t = site M N t - site M P t := by
  ext i j
  rw [site_entry, Matrix.sub_apply, Matrix.sub_apply, site_entry, site_entry, sub_mul]

theorem site_smul (M N : Matrix A B ℂ) (t : Fin n) (z : ℂ) :
    site M (z • N) t = z • site M N t := by
  ext i j
  simp only [site_entry, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem site_real (M N : Matrix A B ℂ) (t : Fin n) (z : ℝ) :
    site M (z • N) t = z • site M N t := by
  rw [← real_smul, site_smul, real_smul]

theorem site_mul [Fintype B] (M P : Matrix A B ℂ) (N Q : Matrix B C ℂ) (t : Fin n) :
    site M P t * site N Q t = site (M*N) (P*Q) t := by
  unfold site
  rw [Words.tensor_mul]
  congr 1
  funext i
  split <;> rfl

theorem site_power [Fintype B] (M P : Matrix A B ℂ) (N : Matrix B C ℂ) (t : Fin n) :
    site M P t * power n N = site (M*N) (P*N) t := by
  rw [← site_self N t, site_mul]

theorem power_site [Fintype B] (M : Matrix A B ℂ) (N Q : Matrix B C ℂ) (t : Fin n) :
    power n M * site N Q t = site (M*N) (M*Q) t := by
  rw [← site_self M t, site_mul]

theorem site_adjoint (M N : Matrix A B ℂ) (t : Fin n) :
    (site M N t)ᴴ = site Mᴴ Nᴴ t := by
  unfold site
  rw [Words.tensor_adjoint]
  congr 1
  funext i
  split <;> rfl

theorem site_transpose (M N : Matrix A B ℂ) (t : Fin n) :
    (site M N t)ᵀ = site Mᵀ Nᵀ t := by
  ext i j
  simp [Matrix.transpose_apply, site_entry]

variable [Fintype A] [DecidableEq A]
theorem sqrt_adjoint (M : CMatrix A) : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
  (CFC.sqrt_nonneg M).posSemidef.isHermitian

theorem power_nonneg (n : ℕ) {M : CMatrix A} (h : 0 ≤ M) : 0 ≤ power n M := by
  have hp := posSemidef_conjTranspose_mul_self (power n (CFC.sqrt M))
  rw [power_adjoint, sqrt_adjoint, power_mul, CFC.sqrt_mul_sqrt_self _ h] at hp
  exact hp.nonneg

theorem site_nonneg {M P : CMatrix A} (hm : 0 ≤ M) (hp : 0 ≤ P) (t : Fin n) :
    0 ≤ site M P t := by
  have hs := posSemidef_conjTranspose_mul_self (site (CFC.sqrt M) (CFC.sqrt P) t)
  rw [site_adjoint, sqrt_adjoint, sqrt_adjoint, site_mul,
    CFC.sqrt_mul_sqrt_self _ hm, CFC.sqrt_mul_sqrt_self _ hp] at hs
  exact hs.nonneg

theorem site_mono {M P Q : CMatrix A} (hm : 0 ≤ M) (hp : P ≤ Q) (t : Fin n) :
    site M P t ≤ site M Q t := by
  rw [← sub_nonneg, ← site_sub]
  exact site_nonneg hm (sub_nonneg.mpr hp) _

theorem sum_site_le {M P : CMatrix A} {b : ℝ} (hm : 0 ≤ M) (hp : P ≤ b • M) (n : ℕ) :
    ∑ t : Fin n, site M P t ≤ (n * b) • power n M := by
  refine (Finset.sum_le_sum (fun t _ => site_mono hm hp t)).trans ?_
  simp only [site_real, site_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_smul, Nat.cast_smul_eq_nsmul]

theorem sum_success_site_le {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/4) {x : Raw A}
    (hx : ‖scaled x‖ ≤ 1/2) (n : ℕ) :
    ∑ t : Fin n, site (success p x) 1 t ≤ (2 * n : ℝ) • power n (success p x) := by
  rw [mul_comm]
  apply sum_site_le (success_posDef hp hq hx).posSemidef.nonneg
  have h := smul_le_smul_of_nonneg_left (success_lower hp hq hx)
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa [smul_smul] using h

end QuantumSwitch.Accuracy.Score
