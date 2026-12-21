import Accuracy.Optimal.Precision.Support
import Accuracy.Optimal.Precision.ActiveChange
import Accuracy.Optimal.Shared.Mixed.Chart

/-! # Both index orders of a single physical link have the required norm -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision

variable {k K : ℕ} (G : Geometry k) (O : Angles k K) (a : Tag K)

def forwardOrder : Equiv.Perm (Fin 4) where
  toFun := ![1,0,3,2]
  invFun := ![1,0,3,2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def reverseOrder : Equiv.Perm (Fin 4) where
  toFun := ![3,0,1,2]
  invFun := ![1,2,3,0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def short (c d : Bit) (i j : Fin k) := energy G O c d (i,j) a

theorem forward_eq : Mixed.block (short G O a 0 1) =
    (k:ℂ)⁻¹ • Prior.permute forwardOrder (linkMetric G O a) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Mixed.block,Matrix.of_apply,short,energy_forward]
  rfl

theorem reverse_eq : Mixed.reverse (short G O a 0 1) =
    (k:ℂ)⁻¹ • Prior.permute reverseOrder (linkMetric G O a) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Mixed.reverse,Matrix.of_apply,short,energy_forward]
  rfl

theorem forward_adj : Mixed.block (short G O a 1 0) = (Mixed.block (short G O a 0 1))ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrArg (fun B => B x y) (energy_reverse G O (j,i) a 0 1)

theorem reverse_adj : Mixed.reverse (short G O a 1 0) = (Mixed.reverse (short G O a 0 1))ᴴ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrArg (fun B => B y x) (energy_reverse G O (j,i) a 0 1)

variable {G O} {z : ℝ}

theorem short_bound (hG : Prior.Allowed O z G) {c d : Bit} (h : c ≠ d) :
    Bound ((z/k)^2) (Mixed.block (short G O a c d)) ∧
    Bound ((z/k)^2) (Mixed.reverse (short G O a c d)) := by
  have hb (p : Equiv.Perm (Fin 4)) :
      Bound ((z/k)^2) ((k:ℂ)⁻¹ • Prior.permute p (linkMetric G O a)) := by
    simpa [div_eq_mul_inv,mul_pow,mul_comm (z^2)] using (hG.all a p).scalar ((k:ℂ)⁻¹)
  rcases (by decide : ∀ u v : Bit, u ≠ v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) c d h with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [forward_eq,reverse_eq]
    exact ⟨hb _,hb _⟩
  · rw [forward_adj,reverse_adj,forward_eq,reverse_eq]
    exact ⟨(hb _).adjoint (sq_nonneg _),(hb _).adjoint (sq_nonneg _)⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Link
