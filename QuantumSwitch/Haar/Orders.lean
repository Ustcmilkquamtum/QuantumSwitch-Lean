import QuantumSwitch.Haar.OrbitNorm

/-! # Scaled Kraus products in the two control orders -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

def factor (K R : Type) [Fintype K] [Fintype R] : ℂ :=
  (Fintype.card R : ℂ) / (Real.sqrt (Fintype.card K) : ℂ)

theorem factor_sq (K R : Type) [Fintype K] [Fintype R] :
    ‖factor K R‖^2 = (Fintype.card R:ℝ)^2 / Fintype.card K := by
  rw [factor,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by positivity)]

theorem factor_conj (K R : Type) [Fintype K] [Fintype R] :
    conj (factor K R) = factor K R := by simp [factor]

variable {K R : Type} [Fintype K] [Fintype R]

def order0 (W V : StiefelArray K R) : Bundle K R :=
  factor K R • productMap W V

def order1 (W V : StiefelArray K R) : Bundle K R :=
  (factor K R • productMap V W).submatrix id Prod.swap

def gram0 (W V : StiefelArray K R) : Matrix (R × R) (R × R) ℂ :=
  (order0 W V)ᴴ * order0 W V

def gram1 (W V : StiefelArray K R) : Matrix (R × R) (R × R) ℂ :=
  (order1 W V)ᴴ * order1 W V

theorem order0_apply (W V : StiefelArray K R) (a b : K) (i j : R) :
    order0 W V (a,b) (i,j) = factor K R * ∑ c, V (b,j) c * W (c,i) a := by
  simp only [order0,productMap,opBlock,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    Matrix.mul_apply]

theorem order1_apply (W V : StiefelArray K R) (a b : K) (i j : R) :
    order1 W V (a,b) (i,j) = factor K R * ∑ c, W (b,i) c * V (c,j) a := by
  exact order0_apply V W a b j i

theorem order0_continuous : Continuous (Function.uncurry (order0 (K := K) (R := R))) :=
  (continuous_const (y := factor K R)).smul productMap_continuous

theorem order1_continuous : Continuous (Function.uncurry (order1 (K := K) (R := R))) :=
  continuous_matrix fun p t =>
    (order0_continuous.comp continuous_swap).matrix_elem p t.swap

theorem gram0_continuous : Continuous (Function.uncurry (gram0 (K := K) (R := R))) :=
  order0_continuous.matrix_conjTranspose.matrix_mul order0_continuous

theorem gram1_continuous : Continuous (Function.uncurry (gram1 (K := K) (R := R))) :=
  order1_continuous.matrix_conjTranspose.matrix_mul order1_continuous

end QuantumSwitch.Haar
