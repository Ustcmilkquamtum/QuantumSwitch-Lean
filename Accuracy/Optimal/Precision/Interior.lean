import Accuracy.Optimal.Precision.Channel

/-!
# Exact middle-wire cancellation on the two logical experiments

The two link factors form TᴴT only in the BA experiment. In AB the
middle frame is the ordinary computational basis.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def privateA (G : Geometry k) (O : Angles k K) (a : Tag K)
    (c : Bit) (x i : Fin k) (e : Env k K) : ℂ :=
  if e.1 = none then left (rotated G (O (angle a c)) c (x,i)) e.2 else 0

def privateB (c : Bit) (x i : Fin k) (e : Env k K) : ℂ :=
  if e.1 = none then left (ket (c,x,i)) e.2 else 0

def starB (e : Env k K) : ℂ := if e = (none,.inr ()) then 1 else 0

theorem coreA_0 (G : Geometry k) (O : Angles k K) (V : Basis k)
    (a : Tag K) (c : Bit) (i : Fin k) (e : Raw k) (y : Port k K) :
    coreA G O V e y (a,0,c,i) = bell k * ∑ x,
      axis a 1 (1 : Basis k) c x y * left (rotated G (O (angle a c)) c (x,i)) e := by
  cases e <;> simp [coreA, darkA, emission, payloadA, xy, screen, stage, left]

theorem coreA_1 (G : Geometry k) (O : Angles k K) (V : Basis k)
    (a : Tag K) (c : Bit) (x : Fin k) (e : Raw k) (y : Port k K) :
    coreA G O V e y (a,1,c,x) = bell k * ∑ i,
      axis a 0 V c i y * left (rotated G (O (angle a c)) c (x,i)) e := by
  cases e <;> simp [coreA, darkA, emission, payloadA, xy, screen, stage, left]

theorem coreB_0 (F : Frames k K) (a : Tag K) (c : Bit) (i : Fin k)
    (e : Raw k) (y : Port k K) :
    coreB F e y (a,0,c,i) = bell k * ∑ x,
      axis a 1 (F.T a) c x y * left (ket (c,x,i)) e := by
  cases e <;> simp [coreB, darkB, emission, payloadB, xy, screen, stage, left, coeff, bright]

theorem coreB_1 (F : Frames k K) (a : Tag K) (c : Bit) (x : Fin k)
    (e : Raw k) (y : Port k K) :
    coreB F e y (a,1,c,x) = bell 2 * axis a 3 F.U c x y *
        (if e = .inr () then 1 else 0) +
      bell 2 * (bell k * ∑ i, axis a 2 F.VB c i y * left (ket (c,x,i)) e) := by
  cases e <;> simp [coreB, darkB, emission, payloadB, xy, screen, stage, left, coeff, bright]

theorem axis_identity (a : Tag K) (c : Bit) (x : Fin k) (y : Port k K) :
    axis a 1 (1 : Basis k) c x y = if y = codePort (a,1,c,x) then 1 else 0 := by
  rcases y with ⟨d,r,p⟩
  simp [axis, embed, column, Matrix.one_apply, codePort, ite_and]

theorem axis_sum (a : Tag K) (c : Bit) (x : Fin k) (T : Basis k)
    (f : Port k K → ℂ) :
    (∑ y, f y * axis a 1 T c x y) =
      ∑ t : Data k, f (codePort (a,1,t)) * T.val t (c,x) := by
  simp [axis, embed, column, Fintype.sum_prod_type, ite_and, mul_ite, codePort]

theorem cancel_link (T : Basis k) (v : Data k) (f : Data k → ℂ) :
    (∑ t, (∑ u, f u * conj (T.val t u)) * T.val t v) = f v := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, show ∀ u : Data k,
      (∑ t, conj (T.val t u) * T.val t v) = if u = v then 1 else 0 from
    fun u => column_pair T u.1 v.1 u.2 v.2]
  simp [mul_ite]

variable [NeZero k] [NeZero K]

theorem start_A (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (a : Tag K) (c : Bit) (i : Fin k) (e : Env k K) (f : Port k K → ℂ) :
    (∑ y, f y * boxA G O F e y (codePort (a,0,c,i))) =
      ∑ x, f (codePort (a,1,c,x)) * (bell k * privateA G O a c x i e) := by
  by_cases h : e.1 = none
  · simp only [boxA_start, ite_eq_left h, coreA_0, axis_identity, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [privateA,h,ite_mul,mul_ite]
  · simp [boxA_start,privateA,h]

theorem start_B (F : Frames k K) (a : Tag K) (c : Bit) (i : Fin k)
    (e : Env k K) (f : Port k K → ℂ) :
    (∑ y, f y * boxB F e y (codePort (a,0,c,i))) =
      ∑ x, (∑ y, f y * axis a 1 (F.T a) c x y) * (bell k * privateB c x i e) := by
  by_cases h : e.1 = none
  · simp only [boxB_code, ite_eq_left h, coreB_0, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [privateB, ite_eq_left h]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp [boxB_code, privateB, h]

theorem finish_A (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (x : Fin k) (e : Env k K) (y : Port k K) :
    (∑ u, boxA G O F e y u * axis a 1 (F.T a) c x u) =
      bell k * ∑ i, axis a 0 F.VA c i y * privateA G O a c x i e := by
  rw [axis_sum]
  by_cases h : e.1 = none
  · simp only [boxA_middle, ite_eq_left h, privateA]
    rw [cancel_link (F.T a) (c,x) (fun j => coreA G O F.VA e.2 y (a,1,j)), coreA_1]
  · simp [boxA_middle,privateA,h]

theorem finish_B (F : Frames k K) (a : Tag K) (c : Bit) (x : Fin k)
    (e : Env k K) (y : Port k K) :
    boxB F e y (codePort (a,1,c,x)) = bell 2 * axis a 3 F.U c x y * starB e +
      bell 2 * (bell k * ∑ i, axis a 2 F.VB c i y * privateB c x i e) := by
  rcases e with ⟨f,e⟩
  by_cases h : f = none <;> simp [boxB_code, coreB_1, starB, privateB, h]

end QuantumSwitch.Accuracy.Optimal.Precision
