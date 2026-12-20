import Accuracy.Allocation.Physical.Stopped
import Accuracy.Allocation.Model

/-! # The slot amplitude of a stopped history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T X Y : Register}
  (P : Stop I T X Y)

namespace Stop

abbrev records (P : Stop I T X Y) (j : P.back.J) :=
  Words (P.front.m + (P.back.get j).m) (Letter I)

def operator (P : Stop I T X Y) (Z : CMatrix (Pair I)) (s t : ℝ)
    (j : P.back.J) (w : P.records j) : CMatrix T →ₗ[ℂ] Matrix Y X ℂ where
  toFun K :=
    (P.back.get j).amp (L Z) s t (sndWord P.front.m (P.back.get j).m w) *
      ((K ⊗ₖ (1 : CMatrix P.R)) *
        P.front.amp (L Z) s t (fstWord P.front.m (P.back.get j).m w))
  map_add' K K' := by simp [Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add]
  map_smul' z K := by simp [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]

theorem operator_join (Z : CMatrix (Pair I)) (s t : ℝ) (j : P.back.J)
    (x : P.front.letters) (y : (P.back.get j).letters) (K : CMatrix T) :
    P.operator Z s t j (join x y) K =
      (P.back.get j).amp (L Z) s t y *
        ((K ⊗ₖ (1 : CMatrix P.R)) * P.front.amp (L Z) s t x) := by
  simp [operator]

theorem operator_scale {M : ℕ} (h : P.Valid M) (Z : CMatrix (Pair I)) (s t : ℝ)
    (j : P.back.J) (w : P.records j) :
    P.operator Z s t j w = ((s:ℂ)^(M-(P.front.m+(P.back.get j).m)) *
      (t:ℂ)^(P.front.m+(P.back.get j).m)) • P.operator Z 1 1 j w := by
  have he := h.length j
  simp only [Tape.len] at he
  have hq : M-(P.front.m+(P.back.get j).m) = (P.back.get j).q + P.front.q := by omega
  rw [hq,pow_add,pow_add]
  apply LinearMap.ext
  intro K
  simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Tape.amp,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_one,one_pow,mul_one]
  congr 1
  ring

def untwisted (j : P.back.J) (w : P.records j) (K : CMatrix T) :=
  (P.back.get j).W (sndWord P.front.m (P.back.get j).m w) *
    ((K ⊗ₖ (1 : CMatrix P.R)) * P.front.W (fstWord P.front.m (P.back.get j).m w))

theorem operator_power (Z : CMatrix (Pair I)) (j : P.back.J) (w : P.records j)
    (K : CMatrix T) :
    P.operator Z 1 1 j w K =
      ∑ v : P.records j, power (P.front.m + (P.back.get j).m) (L Z) w v •
        P.untwisted j v K := by
  rw [← join_words (r := P.front.m) (u := (P.back.get j).m) w,operator_join,sum_join]
  simp only [power_join,untwisted,join_fst,join_snd,Tape.amp_one,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_smul]

theorem operator_value (Z : CMatrix (Pair I)) (s t : ℝ)
    {U : Type} [Fintype U] (K : U → CMatrix T) (ρ : CMatrix X) :
    (∑ j, ∑ w : P.records j, ∑ l : U, P.operator Z s t j w (K l) * ρ *
      (P.operator Z s t j w (K l))ᴴ) = P.value Z s t (MatrixMap.ofKraus K) ρ := by
  rw [value,bridge,LinearMap.comp_apply,Suffix.action_apply,Comb.kraus_memory (T := T),
    Suffix.process,Ensemble.total]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_join]
  simp only [operator_join,Tape.value,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  conv => lhs; rw [Finset.sum_comm]; arg 2; ext y; rw [Finset.sum_comm]

end Stop

end QuantumSwitch.Accuracy.Allocation.Physical
