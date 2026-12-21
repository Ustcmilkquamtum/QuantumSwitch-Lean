import Accuracy.Optimal.Precision.Backward

/-!
# Normalization and orientation of a single transferred record

The test on a released register includes both group labels. Its
coefficient cancels the physical amplitude on the two legs. A failed
test and every unselected primary label give zero on both sides.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open Moments

variable {q R : ℕ}

def expose (A : CMatrix (Record k)) : CMatrix (Release k) :=
  Matrix.of fun i j => match i,j with
  | some a, some b => A a b
  | _, _ => 0

def fee (K : ℕ) (B : ℝ) : ℂ := (conj (ampA K B) * ampA K B)⁻¹

def aProbe (K : ℕ) (B : ℝ) (c e : Bit) (Z : CMatrix (Pair k)) :=
  expose (fee K B • move c e Z)

theorem expose_none (A : CMatrix (Record k)) : expose A none none = 0 := rfl
theorem expose_some (A : CMatrix (Record k)) : (expose A).submatrix some some = A := rfl

theorem rawMove_sum {I : Type} [Fintype I] (G : Geometry k) (c e : Bit)
    (D : I → CMatrix (Pair k)) :
    (∑ i, rawMove G c e (D i)) = rawMove G c e (∑ i, D i) := by
  unfold rawMove
  rw [← move_sum,Matrix.mul_sum,Matrix.sum_mul]
  ext (x|x) (y|y) <;> simp [Matrix.sum_apply]

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (D : Bank k K) (h : D.charge R q q)

include h in
theorem pull_probe (a : Tag K) (c e : Bit) (Z : CMatrix (Pair k)) (V : BankValue k K R) :
    (S.routeA D h (picks (some a))).pull (aProbe K S.B c e Z) V =
      rawMove S.G c e (((S.plan D h).C (angle a c))ᴴ * Z *
        (S.plan D h).C (angle a e)) ⊗ₖ V D := by
  rw [pull_A,aProbe,expose_none]
  simp only [zero_smul,Finset.sum_const_zero,add_zero,zero_add,testEffect]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [show picks (some a) a = true by simp [picks],shutter_kept,expose_some,matrix,
      Plan.success_primary,keepRaw_back,Iso.back,fee,
      testA_reciprocal S.G (S.plan D h).C a (ampA_ne S.large)]
    rfl
  · intro b _ hb
    rw [show picks (some a) b = false by simp [picks,Ne.symm hb],shutter_hidden,expose_none]
    simp [Iso.back]

def adjustProbe (a : Tag K) (Z : CMatrix (Pair k)) :=
  aProbe K S.B 0 1 ((S.O a.1).val * Z * (S.O a.2).valᴴ)

include h in
theorem pay_probe (a : Tag K) (Z : CMatrix (Pair k)) (x y : Env k K)
    (V : BankValue k K R) :
    pay (S.invoiceA (some a) (S.adjustProbe a Z) V) x y D =
      effective (S.G.Rᴴ * move 0 1 (calibrated S.O (S.plan D h).C a Z) * S.G.R) x y • V D := by
  rcases x with ⟨r,u⟩
  rcases y with ⟨t,v⟩
  have he : calibrated S.O (S.plan D h).C a Z =
      ((S.plan D h).C a.1)ᴴ * ((S.O a.1).val * Z * (S.O a.2).valᴴ) * (S.plan D h).C a.2 := by
    simp only [calibrated,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [raw_effective,he]
  by_cases hr : r = t
  · subst t
    ext i j
    simp only [pay,ite_true,Pipe.port,Matrix.of_apply,invoiceA,dite_eq_left h,adjustProbe,
      pull_probe,angle_zero,angle_one,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  · simp [pay,hr]

include h in
theorem pay_average (p r : Pair k) (x y : Env k K) (V : BankValue k K R) :
    (∑ a, pay (S.invoiceA (some a) (S.adjustProbe a (unit p r)) V) x y D) =
      ((K:ℂ)^2 * adjust S.G p r x y) • V D := by
  simp only [pay_probe S D h]
  rw [← Finset.sum_smul]
  rcases x with ⟨r',u⟩
  rcases y with ⟨t,v⟩
  unfold adjust
  by_cases hr : r' = t
  · simp only [raw_effective,hr,ite_true,← Matrix.sum_apply,rawMove_sum,
      calibration_sum S.O (S.plan D h).C (S.ready D h).cal.exact_sum,
      rawMove_scale,Matrix.smul_apply,smul_eq_mul]
  · simp only [raw_effective,hr,ite_false,Finset.sum_const_zero,mul_zero]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
