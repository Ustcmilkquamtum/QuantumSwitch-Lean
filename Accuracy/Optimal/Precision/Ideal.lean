import Accuracy.Optimal.Precision.Interior
import Accuracy.Optimal.Precision.Endpoint

/-!
# Exact ideal switch vectors in the common Kraus environment

The ordinary and reversed orders use the same ordered pair of private
indices. The lower AB component is precisely the exchanged BA component
times the failure amplitude, before any private analysis.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev Joint (k K : ℕ) := Env k K × Env k K

def success (G : Geometry k) (O : Angles k K) (a : Tag K)
    (c : Bit) (e : Joint k K) (p : Pair k) : ℂ :=
  bell 2 * bell k ^ 2 * privateA G O a c p.1 p.2 e.1 * starB e.2

def reverse (G : Geometry k) (O : Angles k K) (a : Tag K)
    (c : Bit) (e : Joint k K) (p : Pair k) : ℂ :=
  bell k ^ 3 * ∑ x, privateA G O a c x p.1 e.1 * privateB c x p.2 e.2

def failure (G : Geometry k) (O : Angles k K) (a : Tag K)
    (c : Bit) (e : Joint k K) (p : Pair k) : ℂ :=
  bell 2 * reverse G O a c e p.swap

def swap (k : ℕ) : CMatrix (Pair k) :=
  Matrix.of fun p q => if p.swap = q then 1 else 0

theorem swap_apply (v : Pair k → ℂ) (p : Pair k) : (swap k *ᵥ v) p = v p.swap := by
  simp [swap,Matrix.mulVec,dotProduct,ite_mul]

theorem swap_iso (k : ℕ) : (swap k)ᴴ * swap k = 1 := by
  ext p q
  simp [swap,Matrix.mul_apply, Matrix.one_apply, mul_ite, Prod.swap_eq_iff_eq_swap]
  simp only [eq_comm (a := q)]

theorem failure_eq (G : Geometry k) (O : Angles k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    failure G O a c e = bell 2 • (swap k *ᵥ reverse G O a c e) := by
  funext p
  rw [Pi.smul_apply, smul_eq_mul, swap_apply]
  rfl

variable [NeZero k] [NeZero K]

def ideal (G : Geometry k) (O : Angles k K) (F : Frames k K) (e : Joint k K) :
    CMatrix (WireOut k K) := switchOp (boxA G O F e.1) (boxB F e.2)

theorem ideal_map (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    (qSwitch (chanA G O F) (chanB F)).map = MatrixMap.ofKraus (ideal G O F) :=
  qSwitch_map_eq_ofKraus _ _ (K := boxA G O F) (L := boxB F) rfl rfl

theorem forward_column (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (i : Fin k) (e : Joint k K) (y : Port k K) :
    bell k * (boxB F e.2 * boxA G O F e.1) y (codePort (a,0,c,i)) =
      (∑ x, axis a 3 F.U c x y * success G O a c e (x,i)) +
      ∑ j, axis a 2 F.VB c j y * failure G O a c e (j,i) := by
  rw [Matrix.mul_apply, start_A]
  simp only [finish_B, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by unfold success; ring
  · simp only [failure, reverse, Prod.swap, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem backward_column (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (i : Fin k) (e : Joint k K) (y : Port k K) :
    bell k * (boxA G O F e.1 * boxB F e.2) y (codePort (a,0,c,i)) =
      ∑ j, axis a 0 F.VA c j y * reverse G O a c e (j,i) := by
  rw [Matrix.mul_apply, start_B]
  simp only [finish_A, reverse, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ideal_AB (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    runVec (ideal G O F) (initial k a 0 c) e =
      upper a F c *ᵥ success G O a c e + lower a F c *ᵥ failure G O a c e := by
  funext ⟨⟨b,y⟩,i⟩
  fin_cases b <;> simp [run_initial, ideal, upper, lower, answer_apply, forward_column]

theorem ideal_BA (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    runVec (ideal G O F) (initial k a 1 c) e = other a F c *ᵥ reverse G O a c e := by
  funext ⟨⟨b,y⟩,i⟩
  fin_cases b <;> simp [run_initial, ideal, other, answer_apply, backward_column]

theorem ideal_upper (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    (upper a F c)ᴴ *ᵥ runVec (ideal G O F) (initial k a 0 c) e = success G O a c e := by
  rw [ideal_AB, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    upper_iso, upper_lower, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

theorem ideal_lower (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    (lower a F c)ᴴ *ᵥ runVec (ideal G O F) (initial k a 0 c) e = failure G O a c e := by
  rw [ideal_AB, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    lower_iso, lower_upper, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]

theorem ideal_other (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K)
    (c : Bit) (e : Joint k K) :
    (other a F c)ᴴ *ᵥ runVec (ideal G O F) (initial k a 1 c) e = reverse G O a c e := by
  rw [ideal_BA, Matrix.mulVec_mulVec, other_iso, Matrix.one_mulVec]

end QuantumSwitch.Accuracy.Optimal.Precision
