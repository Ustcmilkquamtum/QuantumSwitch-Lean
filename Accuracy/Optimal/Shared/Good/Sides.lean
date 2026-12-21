import Accuracy.Optimal.Shared.Good.Bell
import Accuracy.Optimal.Shared.Good.Tilt

/-! # The cutoff and the Bell bound for either private coordinate -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

def bothSwap (k q : ℕ) (b : Bit) :=
  Equiv.prodCongr (tapeSwap k q b) (Equiv.refl (Fin k))

theorem single_unit (i j : Fin k) : Matrix.single i j (1:ℂ) = columnUnit (i,j) := by
  ext x y
  simp [columnUnit,unitEntry,Matrix.single_apply]

theorem bell_transfer (b : Bit) (t : Mask q) :
    (bellList t).submatrix (bothSwap k q b) (bothSwap k q b) = jointBell b t := by
  have he (s : Fin q) (i j : Fin k) :
      mirror b (atSite s (factor (Matrix.single i j (1:ℂ)) 1)) =
        atSite s (EX b i j) := by
    rw [site_mirror,factor_coord,single_unit]
    rfl
  ext u v
  rw [submatrix_apply,bellList,jointBell,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun A => A u.1 v.1 * columnUnit (i,j) u.2 v.2) (he s i j)

theorem trim_transfer (b : Bit) (h : ℕ) :
    (trim k q h ⊗ₖ (1 : CMatrix (Fin k))).submatrix (bothSwap k q b) (bothSwap k q b) =
      cut k q h b ⊗ₖ (1 : CMatrix (Fin k)) := by
  ext u v
  rfl

theorem rewire {X : Type} [Fintype X] {A B : CMatrix X} (e : X ≃ X) (h : A ≤ B) :
    A.submatrix e e ≤ B.submatrix e e :=
  (Matrix.le_iff.mp h).submatrix e

theorem rewire_mul {X : Type} [Fintype X] (e : X ≃ X) (A B : CMatrix X) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (Matrix.submatrix_mul_equiv A B e e e).symm

theorem good_tape [NeZero k] (b : Bit) (h : ℕ) {A : ℝ}
    (ha : (k:ℝ) + ↑(h+1) ≤ A) :
    GoodTape b A (cut k q h b) (cut k q (h+1) b) := by
  refine ⟨cut_proj _ _,cut_proj _ _,cut_cover _ _,cut_insert _ _,fun u => ?_⟩
  have hx := (bell_le (k:=k) u (Nat.succ_pos h)).trans
    (smul_le_smul_of_nonneg_right ha (by simp : 0 ≤ (1 : CMatrix (Tape k q × Fin k))))
  have he := rewire (bothSwap k q b) hx
  rw [submatrix_smul,Pi.smul_apply,Pi.smul_apply,submatrix_one_equiv,rewire_mul,rewire_mul,
    bell_transfer,trim_transfer] at he
  exact he

theorem power_transfer (b : Bit) {v : Fin k → ℂ} (hv : weight v = 1) (η : ℝ) :
    mirror b (power q (1 + η • (uniform v hv).select)) = power q (test b v η) := by
  have he := factor_coord b (ray v)
  rw [← uniform_select v hv] at he
  ext x y
  simp only [mirror,submatrix_apply,power,Words.tensor_entry,test]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← he]
  simp [Matrix.one_apply,tapeSwap]

theorem cut_tail [NeZero k] (F : RowRule (Fin k) q) {h : ℕ} (hh : 0 < h) (b : Bit)
    {θ : ℝ} (ht : 0 ≤ θ) :
    1 - cut k q (h-1) b ≤ (symDimension k h * Real.exp (-θ*h)) •
      ∑ j, F.weight j • power q (test b (F.sample j) (Real.exp θ - 1)) := by
  have he := rewire (tapeSwap k q b) (trim_bound F hh ht)
  have hm :
      mirror b (∑ j, F.weight j • power q (1 + (Real.exp θ - 1) •
        (uniform (F.sample j) (rule_unit F j)).select)) =
      ∑ j, F.weight j • power q (test b (F.sample j) (Real.exp θ - 1)) := by
    ext x y
    simp only [mirror,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun A => F.weight j • A x y)
      (power_transfer (q:=q) b (rule_unit F j) _)
  rw [cut,← hm,mirror,mirror]
  simpa only [submatrix_sub,submatrix_one_equiv,submatrix_smul,Pi.smul_apply,Pi.sub_apply] using he

end QuantumSwitch.Accuracy.Optimal.Shared.Good
