import Accuracy.Allocation.Test.Bell
import Accuracy.Allocation.Test.Null

/-! # Comparing amplitudes on two inputs with a coherent reference tag -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

abbrev Ket (X : Type) := Matrix X Unit ℂ
abbrev bitScale := bellScale (Fin 2)

def tag (P R : Ket X) : Matrix X (Fin 2) ℂ :=
  Matrix.of fun x b => bitScale * (if b = 0 then P x () else R x ())

def readTag (B D : Matrix Y X ℂ) : Matrix Y (Fin 2 × X) ℂ :=
  Matrix.of fun y z => bitScale * (if z.1 = 0 then B y z.2 else -D y z.2)

theorem half : bitScale * bitScale = (2:ℂ)⁻¹ := by simpa using (bell_square (I := Fin 2))

omit [DecidableEq X] in
theorem tag_mass {P R : Ket X} (hp : mass P = 1) (hr : mass R = 1) : mass (tag P R) = 1 := by
  have hb : ‖bitScale‖^2 = (2:ℝ)⁻¹ := by simpa using (bell_norm (I := Fin 2))
  simp only [mass_abs,Fintype.sum_prod_type,Fintype.sum_unique] at hp hr
  rw [mass_abs,Fintype.sum_prod_type]
  simp [tag,Fin.sum_univ_two,mul_pow,hb,sum_add_distrib,← mul_sum,hp,hr]
  norm_num

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem tag_gram (B D : Matrix Y X ℂ) :
    readTag B D * (readTag B D)ᴴ = ((2:ℝ)⁻¹) • (B * Bᴴ + D * Dᴴ) := by
  ext i j
  have hs : star bitScale = bitScale := bell_real
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,conjTranspose_apply,
    readTag,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,star_mul,hs,
    Complex.real_smul]
  simp only [ite_true,one_ne_zero,ite_false,star_neg,neg_mul,mul_neg,neg_neg,
    Complex.ofReal_inv,Complex.ofReal_ofNat, mul_add, mul_sum]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [← half] <;> ring

theorem output_gram (B : Matrix Y X ℂ) (hb : ‖B‖ ≤ 1) : B * Bᴴ ≤ 1 := by
  simpa using (TwoSided.opNorm_le_one_iff_gram_le_one Bᴴ).mp
    (by rwa [l2_opNorm_conjTranspose])

theorem tag_norm {B D : Matrix Y X ℂ} (hb : ‖B‖ ≤ 1) (hd : ‖D‖ ≤ 1) :
    ‖readTag B D‖ ≤ 1 := by
  rw [← l2_opNorm_conjTranspose,TwoSided.opNorm_le_one_iff_gram_le_one,conjTranspose_conjTranspose,
    tag_gram]
  refine (smul_le_smul_of_nonneg_left (add_le_add (output_gram B hb) (output_gram D hd))
    (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans_eq ?_
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem tag_apply (P R : Ket X) (B D : Matrix Y X ℂ) (O : CMatrix X) :
    readTag B D * col (O * tag P R) =
      ((2:ℂ)⁻¹) • (B * (O * P) - D * (O * R)) := by
  ext y t
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,readTag,col,tag,
    Matrix.of_apply,ite_true,one_ne_zero,ite_false,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  cases t
  simp only [← half,mul_sub,mul_sum]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x _
    exact sum_congr rfl fun i _ => by ring
  · apply sum_congr rfl
    intro x _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring

omit [DecidableEq X] in
theorem half_mass (V : Ket X) : mass (((2:ℂ)⁻¹) • V) = mass V / 4 := by
  simp only [mass_abs,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,norm_inv,
    Complex.norm_ofNat,← mul_sum]
  ring

end QuantumSwitch.Accuracy.Allocation.Test
