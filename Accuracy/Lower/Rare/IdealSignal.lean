import Accuracy.Lower.Rare.SignalFilter
import QuantumSwitch.Haar.Purity

/-!
# Clean component of the ideal switch

The two orders have the same private labels. The amplitude on these
labels is exactly p(1−η)/r times the indicated scaled Kraus product.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_scale bell)
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]
    {k n r : ℕ}

def columns (S : Matrix X Y ℂ) (z : Y × X) := S z.2 z.1

theorem columns_pair (S T : Matrix X Y ℂ) :
    overlap (columns S) (columns T) = (Sᴴ * T).trace := by
  simp only [overlap,Fintype.sum_prod_type,columns,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,starRingEnd_apply]

theorem columns_norm (S : Matrix X Y ℂ) :
    weight (columns S) = (Sᴴ * S).trace.re := by
  rw [← columns_pair,overlap_self,Complex.ofReal_re]

omit [Fintype Y] in
theorem columns_signal (S : Matrix X Y ℂ) (a : ℂ) :
    signal S (a • columns S) = a • columns (Sᴴ * S) := by
  funext ⟨p,q⟩
  simp only [signal,Pi.smul_apply,columns,Matrix.mulVec,dotProduct,smul_eq_mul,
    Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem columns_correlation (S T : Matrix X Y ℂ) (a : ℝ) :
    correlation S T ((a:ℂ) • columns S) ((a:ℂ) • columns T) =
      ((a^2:ℝ) : ℂ) * ((Tᴴ * T) * (Sᴴ * S)).trace := by
  rw [correlation,columns_signal,columns_signal,overlap_smul_left,overlap_smul_right,
    columns_pair,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm,Complex.conj_ofReal,Complex.ofReal_pow,sq,mul_assoc]

namespace Experiment

variable (G : Experiment k r n)

def order (b : Bit) : Matrix (Pair k) (Pair r) ℂ :=
  if b = 0 then Haar.order0 G.W G.V else Haar.order1 G.W G.V

def magnitude : ℝ := G.P.p * (1-G.N.η.p) / r

def expense : ℝ := cost (G.order 1) (G.order 0)

theorem expense_pos : 0 < G.expense := cost_pos _ _

theorem order_entry (b : Bit) (i j : Fin r) (u v : Fin k) :
    G.order b (u,v) (i,j) = Haar.factor (Fin k) (Fin r) *
      logical b (Haar.opBlock G.W i) (Haar.opBlock G.V j) v u := by
  unfold order logical
  split <;> rfl

theorem magnitude_factor [NeZero r] :
    (G.magnitude : ℂ) * Haar.factor (Fin k) (Fin r) =
      G.P.p * (bell k * ((G.N.η.a : ℂ) * G.N.η.a)) := by
  have ha : (G.N.η.a : ℂ) * G.N.η.a = 1 - G.N.η.p := by
    rw [← sq,← Complex.ofReal_pow,G.N.η.a_sq]
    simp
  have hr : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [ha,magnitude,Haar.factor,bell,Fintype.card_fin,Fintype.card_fin]
  push_cast
  field_simp

variable [NeZero k]

def pairIndex : Pair r ↪ Emission k × Emission k where
  toFun p := (G.N.embedding p.1,G.N.embedding p.2)
  inj' _ _ h := Prod.ext (G.N.embedding.injective (congrArg Prod.fst h))
    (G.N.embedding.injective (congrArg Prod.snd h))

omit [NeZero k] in
theorem scale_logical (b : Bit) (a : ℂ) (A B : CMatrix (Fin k)) :
    logical b (a • A) (a • B) = (a*a) • logical b A B := by
  unfold logical
  split <;> rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem clean_sector [NeZero r] (b : Bit) :
    restrictVec G.pairIndex (selected G.target b) =
      (G.magnitude : ℂ) • columns (G.order b) := by
  funext ⟨⟨i,j⟩,u,v⟩
  rw [restrictVec,selected,target,ideal_sector,Pi.smul_apply,columns]
  have ht : triggered (G.channel 0) (G.channel 1) (G.pairIndex (i,j)) = both := rfl
  rw [ht,ite_eq_left rfl,G.P.coefficient_both,smul_eq_mul,G.order_entry]
  change (G.P.p:ℂ) * (bell k * logical b (G.N.operation G.W (G.N.embedding i))
    (G.N.operation G.V (G.N.embedding j)) v u) = _
  rw [G.N.clean_op,G.N.clean_op,scale_logical,Matrix.smul_apply,smul_eq_mul,
    ← mul_assoc (G.magnitude : ℂ),G.magnitude_factor]
  ring

theorem norm_order (b : Bit) : weight (columns (G.order b)) = (r:ℝ)^2 := by
  have he := Haar.Swap.gram_trace G.W G.V G.hw G.hv
  have hf := (Haar.Swap.traces G.W G.V).trans (Haar.Swap.gram_trace G.V G.W G.hv G.hw)
  have hg : ((G.order b)ᴴ * G.order b).trace = (Fintype.card (Fin r) : ℂ)^2 := by
    unfold order
    split
    · exact he
    · exact hf
  rw [columns_norm,hg,Fintype.card_fin,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.ofReal_re]

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
