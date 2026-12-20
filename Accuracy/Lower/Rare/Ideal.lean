import Accuracy.Lower.Rare.Gate

/-!
# The two logical products on a sector of the switch

The same private pair of Kraus labels occurs on the two controls. For
a fixed such pair, the attenuation factor depends on the enabled set
but not on the data, nor on the logical order.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k : ℕ} {E F : Type} [Fintype E] [Fintype F]

def logical (b : Bit) (M N : CMatrix (Fin k)) : CMatrix (Fin k) :=
  if b = 0 then N * M else M * N

def ideal (A : Branches k E) (B : Branches k F) (P : Probability) (z : E × F) :
    CMatrix (View k) :=
  switchOp (A.kraus P 0 z.1) (B.kraus P 1 z.2)

def triggered (A : Branches k E) (B : Branches k F) (z : E × F) : Mask :=
  (A.active z.1,B.active z.2)

theorem ideal_map (A : Branches k E) (B : Branches k F) (P : Probability) :
    (qSwitch (A.channel P 0) (B.channel P 1)).map = MatrixMap.ofKraus (ideal A B P) :=
  qSwitch_map_eq_ofKraus _ _ rfl rfl

private theorem labels (P : Probability) (a b : Bool) (S : Mask) (y : Label) :
    (labelGate P 1 b * labelGate P 0 a) y (S,neither) =
        (if (S,(a,b)) = y then (P.coefficient S (a,b) : ℂ) else 0) ∧
    (labelGate P 0 a * labelGate P 1 b) y (S,neither) =
        (if (S,(a,b)) = y then (P.coefficient S (a,b) : ℂ) else 0) := by
  have calc_order (l m : Bit) (u v : Bool) :
      (labelGate P m v * labelGate P l u) y (S,neither) =
        if flips (mark m v) (flips (mark l u) (S,neither)) = y then
          (P.amplitude (enabled m S) v : ℂ) * P.amplitude (enabled l S) u else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (flips (mark l u) (S,neither))]
    · rw [labelGate,labelGate,Matrix.of_apply,Matrix.of_apply,ite_eq_left rfl,ite_mul,zero_mul]
      rfl
    · intro t _ ht
      rw [labelGate,labelGate,Matrix.of_apply,Matrix.of_apply,ite_eq_right (Ne.symm ht),mul_zero]
    · simp
  rw [calc_order,calc_order,flips_AB,flips_BA]
  simp [enabled,Probability.coefficient,mul_comm]

theorem ideal_entry (A : Branches k E) (B : Branches k F) (P : Probability)
    (z : E × F) (b d : Bit) (S : Mask) (y : Label) (v u : Fin k) :
    ideal A B P z (d,y,v) (b,(S,neither),u) =
      if d = b ∧ (S,triggered A B z) = y then
        (P.coefficient S (triggered A B z) : ℂ) * logical b (A.op z.1) (B.op z.2) v u
      else 0 := by
  rw [ideal,switchOp_apply]
  by_cases h : d = b
  · subst d
    rw [Branches.kraus,Branches.kraus,gate_tensor,gate_tensor,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.kroneckerMap_apply,Matrix.kroneckerMap_apply,
      (labels P _ _ S y).1,(labels P _ _ S y).2]
    simp only [logical,triggered,ite_mul,zero_mul,eq_self,true_and]
    split_ifs <;> rfl
  · simp [h]

end QuantumSwitch.Accuracy.Lower.Rare
