import Accuracy.Optimal.Shared.BPrice.Operator

/-! # Identification of the local forms, including the transposed Y contraction -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

theorem unit_trace (p : Pair k) : (columnUnit p).trace = if p.1 = p.2 then 1 else 0 := by
  rcases p with ⟨x,y⟩
  simp [Matrix.trace,columnUnit,unitEntry,ite_and,eq_comm]

theorem square_trace {P : CMatrix (Fin k)} (hp : IsStarProjection P) (p : Pair k) :
    (P * columnUnit p * P).trace = P p.2 p.1 := by
  calc
    _ = (P * P) p.2 p.1 := by
      rw [Matrix.mul_apply]
      simp only [Matrix.trace,Matrix.diag_apply,filter_entry]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := by rw [hp.isIdempotentElem.eq]

theorem real_trace {P : CMatrix (Fin k)} (hp : IsStarProjection P) :
    (P.trace.re : ℂ) = P.trace := by
  have ht : star P.trace = P.trace := by
    rw [← Matrix.trace_conjTranspose,show Pᴴ = P from hp.isSelfAdjoint]
  apply_fun Complex.im at ht
  rw [Complex.star_def,Complex.conj_im] at ht
  exact Complex.ext (by simp) (by simp; linarith)

theorem real_scalar {X : Type} (r : ℝ) (M : CMatrix X) :
    r • M = (r:ℂ) • M := by ext; simp

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

theorem sumU : (∑ j, U S C a e s F n j j) = stage S C a e s F n 0 (S.activeY C a s n) := by
  unfold U
  rw [← map_sum,← Matrix.sum_mul,← Matrix.mul_sum,col_diag,Matrix.mul_one,
    (Q_proj S C a s n).isIdempotentElem.eq]

theorem sumV : (∑ j, V S C a e s F n j j) = stage S C a e s F n 1 1 := by
  unfold V
  rw [← map_sum,col_diag]

def J := joint (S.activeY C a s n) (U S C a e s F n) (V S C a e s F n)
def Xline := marginalX (S.activeY C a s n) (U S C a e s F n) (V S C a e s F n)
def Yline := marginalY (S.activeY C a s n) (U S C a e s F n) (V S C a e s F n)

theorem joint_eq (p r : Pair k) :
    mix S C a e s F n (columnUnit (p.1,r.1)) (columnUnit (p.2,r.2)) =
      J S C a e s F n p r := by
  rw [mix,square_trace (Q_proj S C a s n),unit_trace]
  simp only [J,joint,reversed,product,U,V,real_scalar,Complex.ofReal_ofNat]
  by_cases h : p.1 = r.1 <;> simp [h]

theorem X_eq (y z : Fin k) :
    mix S C a e s F n (columnUnit (y,z)) 1 = Xline S C a e s F n y z := by
  have hh := Q_proj S C a s n
  rw [mix,unit_trace,Matrix.mul_one,hh.isIdempotentElem.eq,Xline,marginalX,traceLine,sumU]
  simp only [real_scalar,real_trace hh,V,Complex.ofReal_ofNat]
  by_cases h : y = z <;> simp [h,Ne.symm,Matrix.one_apply]

theorem Y_eq (y z : Fin k) :
    mix S C a e s F n 1 (columnUnit (y,z)) = Yline S C a e s F n y z := by
  rw [mix,square_trace (Q_proj S C a s n),Matrix.trace_one,Fintype.card_fin,
    Yline,marginalY,traceLine,sumV]
  simp only [real_scalar,U,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
