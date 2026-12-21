import Accuracy.Optimal.Shared.TapeSymbol
import Accuracy.Optimal.Shared.TapeTilt
import Accuracy.Optimal.Moments.Outside

/-! # Uniform first-row truncation error from the directional count -/

open Matrix QIT
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Lower.Frame Moments ColumnSite

variable {k q : ℕ}

theorem kron_sub {T D : Type} (A B : CMatrix T) (M : CMatrix D) :
    (A - B) ⊗ₖ M = A ⊗ₖ M - B ⊗ₖ M := by
  ext
  simp [sub_mul]

theorem kron_sum {I T D : Type} [Fintype I] (A : I → CMatrix T) (M : CMatrix D) :
    (∑ i, A i) ⊗ₖ M = ∑ i, A i ⊗ₖ M := by
  ext
  simp [Matrix.sum_apply,Finset.sum_mul]

theorem rule_unit (F : RowRule (Fin k) q) (j : Fin F.size) : weight (F.sample j) = 1 :=
  F.unit j

theorem trim_bound [NeZero k] (F : RowRule (Fin k) q) {h : ℕ} (hh : 0 < h)
    {θ : ℝ} (ht : 0 ≤ θ) :
    1 - trim k q (h-1) ≤ (symDimension k h * Real.exp (-θ*h)) •
      ∑ j, F.weight j • power q (1 + (Real.exp θ - 1) •
        (uniform (F.sample j) (rule_unit F j)).select) := by
  simp only [boost_band,band_smul,band_sum]
  rw [← band_one (k:=k) (q:=q),trim,band_sub]
  apply band_mono
  intro s
  have hn : s.card ≤ q := by simpa only [Fintype.card_fin] using s.card_le_univ
  have he := Moments.kron_mono_left (Matrix.PosSemidef.one
    (n := Words s.card (Data k))) (F.row_bound hn hh ht)
  simpa only [kron_sub,Matrix.one_kronecker_one,Fintype.card_fin,smul_kronecker,
    kron_sum,cap] using he

theorem scale_energy {T : Type} [Fintype T] (c : ℝ) (A : CMatrix T) (ξ : T → ℂ) :
    energy (c • A) ξ = c * energy A ξ := by
  rw [energy,energy,smul_mulVec,overlap,overlap]
  simp only [Pi.smul_apply,mul_smul_comm,← Finset.smul_sum]
  rw [Complex.real_smul,Complex.re_ofReal_mul]

theorem cut_weight {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    (R : CMatrix T) (hr : Rᴴ = R) (hs : R * R = R) (ξ : T × D → ℂ) :
    weight (((1-R) ⊗ₖ (1 : CMatrix D)) *ᵥ ξ) =
      energy ((1-R) ⊗ₖ (1 : CMatrix D)) ξ := by
  rw [← energy_one,energy_pull,Matrix.mul_one,conjTranspose_kronecker,conjTranspose_one,
    conjTranspose_sub,conjTranspose_one,hr,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hs,sub_self,sub_zero]

theorem trim_tail [NeZero k] (F : RowRule (Fin k) q) {h : ℕ} (hh : 0 < h)
    {θ A : ℝ} (ht : 0 < θ) (hta : Real.exp θ - 1 ≤ 1/A) (P : Chain k q)
    (hp : P.Controlled A) (V : Basis k) :
    weight (((1-trim k q (h-1)) ⊗ₖ (1 : CMatrix P.Last)) *ᵥ P.run V) ≤
      symDimension k h * Real.exp (-θ*h) * Real.exp (A*k*load q k*(Real.exp θ-1)) := by
  rw [cut_weight _ (trim_adjoint _ _ _) (trim_square _ _ _)]
  refine (energy_mono (Moments.kron_mono_left Matrix.PosSemidef.one
    (trim_bound F hh ht.le)) _).trans ?_
  simp only [smul_kronecker,kron_sum,scale_energy,energy_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (symDimension_pos (NeZero.pos k) _).le (Real.exp_pos _).le)
  have he : 0 < Real.exp θ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (hp.count (uniform (F.sample j) (rule_unit F j)) V he hta (Fin.last q))
    (F.weight_nonneg j))).trans_eq ?_
  rw [← Finset.sum_mul,F.weight_sum,one_mul]

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
