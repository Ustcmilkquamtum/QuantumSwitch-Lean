import Accuracy.Lower.Encoded.Tap

/-! # Extracting the two exact Kraus responses from one encoded query -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap

open Matrix QIT
open scoped ComplexConjugate

variable {P : Probability} {k : ℕ} {X H : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (T : Tap P k X H)

def step (b : Bool) (M : CMatrix (Fin k)) : CMatrix X := Matrix.of fun y x =>
  if (T.origin b y).1 = (T.split x).1 then
    (amplitude (T.amount (T.split x).1) b : ℂ) * M (T.origin b y).2 (T.split x).2
  else 0

def marked (b : Bool) (M : CMatrix X) : Matrix (Bool × X) X ℂ :=
  Matrix.of fun y x => if y.1 = b then M y.2 x else 0

theorem read_mul (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (l : Bit) (b : Bool)
    (M : CMatrix (Fin k)) (x : X) (L : Label) (j : Fin k) (g : H) :
    ((T.receive hp hp' l).matrix * marked b (T.step b M)) ((L,j),g) x =
      terminal P l (T.amount g) b L *
        (if g = (T.split x).1 then
          (amplitude (T.amount (T.split x).1) b : ℂ) * M j (T.split x).2 else 0) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single ((T.origin b).symm (g,j))]
    · simp [receive,marked,step,column]
    · intro z _ hz
      have h : (g,j) ≠ T.origin b z := by
        intro h
        exact hz (by rw [h,Equiv.symm_apply_apply])
      simp only [receive,Matrix.of_apply,column]
      by_cases hj : j = (T.origin b z).2
      · have hg : g ≠ (T.origin b z).1 := fun he => h (Prod.ext he hj)
        simp [hg]
      · simp [hj]
    · simp
  · intro a _ ha
    simp [marked,ha]
  · simp

theorem query_mul (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (l : Bit) (b : Bool)
    (M : CMatrix (Fin k)) :
    Wires.keep H (gate P l b M) * (T.prepare hp).matrix =
      (T.receive hp hp' l).matrix * marked b (T.step b M) := by
  ext ⟨⟨L,j⟩,g⟩ x
  rw [Wires.keep_mul_apply,read_mul,Fintype.sum_prod_type]
  simp only [prepare,Matrix.of_apply,column,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,gate_tensor,Matrix.kroneckerMap_apply]
  by_cases h : g = (T.split x).1
  · rw [h,ite_eq_left rfl,← mul_assoc,← step_label hp hp' (T.valid _) l b L,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_true]
    ring
  · simp [h]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap
