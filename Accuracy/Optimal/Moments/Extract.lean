import Accuracy.Optimal.Moments.Transfers
import Accuracy.Optimal.Shared.Split

/-!
# Resolving the set of selected sites

All unselected data, including coherences inside the orthogonal
complement of the two axes, remain in a spectator register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker ComplexConjugate

variable {k n : ℕ} {A B C D : Type}

theorem submatrix_injective {f : A → C} {g : B → D}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {M N : Matrix C D ℂ} (h : M.submatrix f g = N.submatrix f g) : M = N := by
  ext i j
  obtain ⟨i,rfl⟩ := hf i
  obtain ⟨j,rfl⟩ := hg j
  exact congrArg (fun Y => Y i j) h

def powerRect (n : ℕ) (P : Matrix A B ℂ) : Matrix (Words n A) (Words n B) ℂ :=
  Words.tensor (fun _ => P)

theorem tensor_distribute (n : ℕ) (P Q : Matrix A B ℂ) :
    powerRect n (P+Q) = ∑ s : Finset (Fin n),
      Words.tensor (fun t => if t ∈ s then P else Q) := by
  ext i j
  simp only [powerRect,Words.tensor_entry,Matrix.add_apply,Matrix.sum_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_congr rfl fun t ht => by rw [ite_eq_left ht]
  exact Finset.prod_congr rfl fun t ht => by rw [ite_eq_right (Finset.mem_compl.mp ht)]

theorem split_constant (s : Finset (Fin n)) (P Q : Matrix A B ℂ) :
    (Words.tensor (fun t => if t ∈ s then P else Q)).submatrix
        (Shared.split A s).symm (Shared.split B s).symm =
      powerRect s.card P ⊗ₖ powerRect (n-s.card) Q := by
  rw [split_tensor]
  simp [Function.comp_def,powerRect]

theorem split_power (s : Finset (Fin n)) (P : CMatrix A) :
    (power n P).submatrix (Shared.split A s).symm (Shared.split A s).symm =
      power s.card P ⊗ₖ power (n-s.card) P := by
  rw [power,split_tensor]
  rfl

namespace Axes
variable (u : Axes k) (s : Finset (Fin n))

abbrev Other (k : ℕ) (s : Finset (Fin n)) := Tape k (n-s.card)
abbrev Part (k : ℕ) (s : Finset (Fin n)) := Words s.card (Data k) × Other k s

def cut : Matrix (Part k s) (Tape k n) ℂ :=
  (powerRect s.card u.embedᴴ ⊗ₖ power (n-s.card) (1-u.select)).submatrix id
    (Shared.split (Release k) s)

theorem cut_split :
    (u.cut s).submatrix id (Shared.split (Release k) s).symm =
      powerRect s.card u.embedᴴ ⊗ₖ power (n-s.card) (1-u.select) := by
  ext
  simp [cut]

theorem residual :
    (1-u.select)ᴴ * (1-u.select) = 1-u.select := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,u.select_adjoint,
    sub_mul,one_mul,mul_sub,mul_one,u.select_sq,sub_self,sub_zero]

theorem cut_gram (a : ℂ) :
    a^s.card • ((u.cut s)ᴴ * u.cut s) =
      Words.tensor (fun t => if t ∈ s then a • u.select else 1-u.select) := by
  let e := (Shared.split (Release k) s).symm
  apply submatrix_injective e.surjective e.surjective
  change a ^ s.card • (((u.cut s)ᴴ * u.cut s).submatrix e e) = _
  rw [← Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) e,
    ← Matrix.conjTranspose_submatrix]
  change a ^ s.card • (((u.cut s).submatrix id e)ᴴ * (u.cut s).submatrix id e) = _
  rw [cut_split,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    power_adjoint,power_mul,u.residual,split_constant]
  have hh : (powerRect s.card u.embedᴴ)ᴴ * powerRect s.card u.embedᴴ =
      power s.card u.select := by
    rw [powerRect,Words.tensor_adjoint,Words.tensor_mul]
    simp [power,u.select_eq]
  rw [hh]
  ext
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,powerRect,power,
    Words.tensor_entry,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,mul_assoc]

theorem cut_total (n : ℕ) (a : ℂ) :
    ∑ s : Finset (Fin n), a^s.card • ((u.cut s)ᴴ * u.cut s) =
      power n (a • u.select + (1-u.select)) := by
  simp_rw [cut_gram]
  exact (tensor_distribute n _ _).symm

theorem cut_intertwine (Z : CMatrix (Data k)) :
    u.cut s * power n (u.represent Z) =
      (power s.card Z ⊗ₖ (1 : CMatrix (Other k s))) * u.cut s := by
  let e := (Shared.split (Release k) s).symm
  have he : u.embedᴴ * u.represent Z = Z * u.embedᴴ := by
    rw [represent,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,select_eq,← Matrix.mul_assoc,
      u.isometry,Matrix.one_mul,sub_self,zero_add,place,← Matrix.mul_assoc,← Matrix.mul_assoc,
      u.isometry,Matrix.one_mul]
  have hr : (1-u.select) * u.represent Z = 1-u.select := by
    simp only [represent,mul_add,sub_mul,mul_sub,one_mul,mul_one,select_sq,select_left]
    abel
  apply submatrix_injective (Function.surjective_id) e.surjective
  rw [← Matrix.submatrix_mul_equiv _ _ id e e,
    ← Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _) e]
  simp only [Equiv.coe_refl,Matrix.submatrix_id_id,e,cut_split,split_power,
    ← Matrix.mul_kronecker_mul,power_mul,hr,Matrix.one_mul]
  simp only [powerRect,power,Words.tensor_mul,he]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
