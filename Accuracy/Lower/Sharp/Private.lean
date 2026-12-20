import Accuracy.Lower.Sharp.Residual
import Accuracy.Lower.Sharp.Entry

/-!
# Basis and minus-control tests in (qubit-private)

The orthogonal complement of the correct basis outcome has total
mass at most ε. The minus-control probability is measured on a
physical plus input. Testing the crossed amplitude directly on an
orthogonal reference gives the private-vector estimate as well.
-/

open Matrix QIT QuantumSwitch.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

variable {M N : ℕ} {ε : ℝ} {c : SwitchCircuit Qubit M N}

theorem ground_actual (t : Plan c) :
    (c.output (tilted 0) (tilted 0)).map = MatrixMap.ofKraus (t.base ground) := by
  rw [← t.kraus]
  apply run_congr
  intro s _
  cases s <;> exact ground_map

theorem match_entry (t : Plan c) (p q i : Bit) :
    (c.output (tilted 0) (tilted 0)).map (Matrix.single (q,i) (p,i) 1) (q,i) (p,i) =
      overlap (t.key p i) (t.key q i) := by
  rw [ground_actual t, ← cross_self, cross_single]
  rfl

theorem basis_error (t : Plan c) (h : c.Simulates ε) (p i : Bit) :
    ∑ y ∈ Finset.univ.erase (p,i), weight (t.amp p i 0 y) ≤ ε := by
  have he := (h (tilted 0) (tilted 0)).symm.basis (p,i) (p,i)
  rw [ideal_ground, Matrix.single_apply_same, Complex.one_re, match_entry t, overlap_self,
    Complex.ofReal_re] at he
  have hnorm := norm_identity t p i 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (p,i)), Plan.amp_key,
    density_zero, one_pow] at hnorm
  linarith

theorem private_weight (t : Plan c) (h : c.Simulates ε) (p q i : Bit) :
    weight (t.key p i - t.key q i) ≤ 8*ε := by
  have he (p q : Bit) : ‖overlap (t.key p i) (t.key q i) - 1‖ ≤ 2 * ε := by
    have hb := Sharp.complete_entry (h (tilted 0) (tilted 0)) (q,i) (p,i) (q,i) (p,i)
    rw [match_entry t, ideal_ground, Matrix.single_apply_same] at hb
    exact hb
  have H := residual_weight (z := 1) (C := 1) (δ := 2 * ε)
    (x := t.key p i) (y := t.key q i) (by simp)
    (by simpa using he p p) (by simpa using he p q)
    (by simpa using he q p) (he q q)
  rw [one_smul] at H
  linarith

theorem private_norm (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε) (i : Bit) :
    Real.sqrt (weight (t.key 0 i - t.key 1 i)) ≤ 4*Real.sqrt ε := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt hε]
  linarith [private_weight t h 0 1 i]

theorem private_total (t : Plan c) (h : c.Simulates ε) (p i : Bit) :
    ∑ y : CT, weight (t.amp p i 0 y - (if y = (p,i) then t.key 0 i else 0)) ≤ 9*ε := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (p,i)), ite_eq_left rfl, Plan.amp_key]
  have he : (∑ y ∈ Finset.univ.erase (p,i),
      weight (t.amp p i 0 y - (if y = (p,i) then t.key 0 i else 0))) =
        ∑ y ∈ Finset.univ.erase (p,i), weight (t.amp p i 0 y) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [ite_eq_right (Finset.mem_erase.mp hy).1, sub_zero]
  rw [he]
  linarith [private_weight t h p 0 i, basis_error t h p i]

private def bare : Op := !![1,1;1,-1]
private def H : CMatrix CT := (Real.sqrt 2 : ℂ)⁻¹ • (bare ⊗ₖ (1 : Op))

private theorem scale_two :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2:ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem hadamard : Hᴴ * H = 1 := by
  have hb : bareᴴ * bare = (2:ℂ) • (1 : Op) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bare, Matrix.mul_apply, Fin.sum_univ_two]
  rw [H, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_two, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, hb,
    Matrix.smul_kronecker, Matrix.one_kronecker_one, smul_smul, inv_mul_cancel₀ (by norm_num),
    one_smul]

def minus (U : CMatrix CT) (i : Bit) :=
  ((U (0,i) (0,i) + U (0,i) (1,i)) - (U (1,i) (0,i) + U (1,i) (1,i))) / 2

private theorem read_minus (U : CMatrix CT) (i : Bit) :
    (H * U * H) (1,i) (0,i) = minus U i := by
  rw [H, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_two]
  simp [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply, bare, minus]
  ring

private def rotate := Paper.Exact.unitaryChannel H hadamard

private theorem minus_weight {J : Type} [Fintype J] (U : J → CMatrix CT)
    (Φ : Channel CT CT) (hΦ : Φ.map = MatrixMap.ofKraus U) (i : Bit) :
    ((rotate.comp (Φ.comp rotate)).map (Matrix.single (0,i) (0,i) 1) (1,i) (1,i)).re =
      weight (fun j => minus (U j) i) := by
  let ρ : CMatrix CT := Matrix.single (0,i) (0,i) 1
  have he : (rotate.comp (Φ.comp rotate)).map ρ =
      cross (fun j => H * U j * H) (fun j => H * U j * H) ρ := by
    change ad H (Φ.map (ad H ρ)) = _
    rw [hΦ, ← cross_self, ad_apply, ad_apply, cross_apply, cross_apply,
      Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change ((rotate.comp (Φ.comp rotate)).map ρ (1,i) (1,i)).re = _
  rw [he]
  unfold ρ
  rw [cross_single]
  simp only [read_minus, Complex.conj_mul', weight, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem minus_test (t : Plan c) (h : c.Simulates ε) (i : Bit) :
    weight (fun k => minus (t.base ground k) i) ≤ ε := by
  have he := (((h (tilted 0) (tilted 0)).pre rotate).post rotate).basis (0,i) (1,i)
  rw [minus_weight _ _ (ground_actual t), minus_weight _ _
    (qSwitch_map_eq_ofKraus _ _ ground_map ground_map)] at he
  have hz (r s : Bit) : minus (switchOp (plain r) (plain s)) i = 0 := by
    simp only [minus, switch_plain]
    simp
  have hv : (fun j : Bit × Bit => minus (switchOp (plain j.1) (plain j.2)) i) = 0 := by
    funext j
    exact hz _ _
  rw [hv,weight_zero,sub_zero] at he
  exact he

end QuantumSwitch.Accuracy.Lower.FirstOrder
