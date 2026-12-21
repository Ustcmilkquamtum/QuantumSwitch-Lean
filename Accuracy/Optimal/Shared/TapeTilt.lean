import Accuracy.Optimal.Shared.TapeSite
import Accuracy.Optimal.Shared.RowTail

/-! # A single X direction at every tape site -/

open Matrix QIT
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Lower.Frame Moments ColumnSite

variable {k q : ℕ}

def uniform (v : Fin k → ℂ) (hv : weight v = 1) : Axes k := ⟨fun _ => v,fun _ => hv⟩

theorem uniform_select (v : Fin k → ℂ) (hv : weight v = 1) :
    (uniform v hv).select = factor (ray v) 1 := by
  rw [Axes.select_eq]
  ext u w
  rcases u with _ | ⟨b,x,a⟩ <;> rcases w with _ | ⟨d,y,r⟩
  · simp [Matrix.mul_apply,factor]
  · simp [Matrix.mul_apply,factor]
  · simp [Matrix.mul_apply,factor]
  · simp [Matrix.mul_apply,factor,uniform,ray,vecMulVec_apply,Matrix.one_apply,
      ite_mul]
    grind

theorem boost_entry (v : Fin k → ℂ) (hv : weight v = 1) (θ : ℝ)
    (x y : Fin k) (a b : Data k) :
    (1 + (Real.exp θ - 1) • (uniform v hv).select)
        (some (a.1,x,a.2)) (some (b.1,y,b.2)) =
      boost v θ x y * (1 : CMatrix (Data k)) a b := by
  rw [uniform_select,Matrix.add_apply,Matrix.smul_apply,boost,Matrix.add_apply,Matrix.smul_apply,add_mul,smul_mul_assoc]
  congr 1
  · rcases a with ⟨c,i⟩
    rcases b with ⟨d,j⟩
    simp only [Matrix.one_apply,Option.some.injEq,Prod.mk.injEq]
    split_ifs <;> simp_all

theorem boost_band (q : ℕ) (v : Fin k → ℂ) (hv : weight v = 1) (θ : ℝ) :
    power q (1 + (Real.exp θ - 1) • (uniform v hv).select) =
      band fun s => wordPower s.card (boost v θ) ⊗ₖ (1 : CMatrix (Words s.card (Data k))) := by
  refine band_ext _ (fun s p z => ?_) (fun s t h p z => ?_)
  · rw [power,Words.tensor_entry,← Finset.prod_mul_prod_compl s,← prod_inside,
      ← prod_outside,Matrix.kroneckerMap_apply,← power_one (T := Data k),
      wordPower,power,Words.tensor_entry,Words.tensor_entry,← Finset.prod_mul_distrib]
    have hn : (1 + (Real.exp θ - 1) • (uniform v hv).select) none none = 1 := by
      simp [uniform_select,factor]
    simp only [inject_inside,boost_entry,inject_none _ (outside_notMem _ _),hn,
      Finset.prod_const_one,mul_one]
  · obtain ⟨i,hi⟩ := mask_witness h p z
    rw [power,Words.tensor_entry]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have he : inject s p i ≠ inject t z i := fun h' => hi (congrArg Option.isSome h')
    rw [uniform_select,Matrix.add_apply,Matrix.smul_apply,factor_inactive _ _ _ _ hi,Matrix.one_apply,
      ite_eq_right he,smul_zero,zero_add]

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
