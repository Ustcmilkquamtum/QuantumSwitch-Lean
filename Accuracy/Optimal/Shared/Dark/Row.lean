import Accuracy.Optimal.Shared.Dark.Local
import Accuracy.Optimal.Precision.ResponseChange

/-! # The B derivative row, including the diagonal terms -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame
open Precision Precision.World

variable {k K : ℕ} [NeZero k] [NeZero K] (w : World k K) (c d : Bit)

def table : Matrix (Env k K × Port k K) (Pair k × Port k K) ℂ :=
  rowTable (T := Device k K) (dB (B K) (World.frames w) c d)

theorem columns (u v : Pair k × Port k K) :
    overlap (fun z => table w c d z u) (fun z => table w c d z v) =
      if u = v ∧ held d u.2 then conj (factor k) * factor k else 0 := by
  rcases u with ⟨⟨i,j⟩,a,s,b,x⟩
  rcases v with ⟨⟨l,t⟩,a',s',b',x'⟩
  simp only [table,rowTable,Matrix.of_apply,overlap,entry]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem (history d j (a,s,b,x)) (Finset.mem_univ _)]
  · by_cases hu : held d (a,s,b,x)
    · by_cases hv : held d (a',s',b',x') ∧ history d j (a,s,b,x) = history d t (a',s',b',x')
      · simp only [and_true,ite_eq_left hu,ite_eq_left hv]
        have e := overlap_smul_left (factor k) (Precision.axis a 2 (w (B K)) c i)
          (factor k • Precision.axis a' 2 (w (B K)) c l)
        conv_rhs at e => rw [overlap_smul_right,axis_pair,column_pair]
        simp only [overlap,Pi.smul_apply,smul_eq_mul] at e
        rw [e]
        simp only [history,held,Prod.mk.injEq,Sum.inl.injEq] at hu hv ⊢
        split_ifs <;> simp <;> grind
      · simp only [hv,ite_false,mul_zero,Finset.sum_const_zero]
        simp only [history,held,Prod.mk.injEq,Sum.inl.injEq] at *
        split_ifs <;> grind
    · simp [hu]
  · intro e _ he
    simp [he]

theorem table_bound : Bound (k : ℝ)⁻¹ (table w c d) := by
  intro v
  let M := table w c d
  have h : M *ᵥ v = ∑ i, v i • (fun z => M z i) := by
    funext z
    simp [Matrix.mulVec,dotProduct,mul_comm]
  change weight (M *ᵥ v) ≤ _
  rw [h,weight_sum]
  · rw [weight,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [weight_scale,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have e := columns w c d i i
    rw [overlap_self] at e
    apply_fun Complex.re at e
    rw [Complex.ofReal_re] at e
    change weight (fun z => table w c d z i) ≤ _
    rw [e]
    split
    · rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
        Complex.normSq_eq_norm_sq,factor,norm_mul,mul_pow,bell_norm_sq,bell_norm_sq]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · simp
  · intro i _ j _ hij
    simp only [overlap_smul_left,overlap_smul_right,M,columns,hij,false_and,
      ite_false,mul_zero]

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
