import Accuracy.Optimal.Moderate.CenteredUnits
import Accuracy.Lower.Frame.SlopeRow

/-! # Orthogonal projection off the scalar matrix units -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} [NeZero k]

def traceless (k : ℕ) : CMatrix (Pair k) :=
  Matrix.of fun r l => (if r = l then 1 else 0) - (if r.1 = r.2 then trUnit l else 0)

theorem traceless_adj (k : ℕ) : (traceless k)ᴴ = traceless k := by
  ext i j
  simp only [Matrix.conjTranspose_apply, show ∀ z : ℂ, star z = conj z from fun _ => rfl,
    traceless, Matrix.of_apply, map_sub, apply_ite (conj : ℂ → ℂ), map_one, map_zero, trUnit_conj]
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [trUnit,hi,hj,eq_comm]

theorem traceless_diag (l : Pair k) : ∑ i, traceless k (i,i) l = 0 := by
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rcases l with ⟨x,y⟩
  by_cases hx : x = y <;> simp [traceless,trUnit,Finset.sum_sub_distrib,ite_and,hx,h]

theorem traceless_sq : traceless k * traceless k = traceless k := by
  ext i j
  rw [Matrix.mul_apply]
  have hl (r : Pair k) : traceless k i r = (if i = r then 1 else 0) -
      (if i.1 = i.2 then trUnit r else 0) := rfl
  simp only [hl,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  suffices (∑ r, if i.1 = i.2 then trUnit r * traceless k r j else 0) = 0 by
    rw [this,sub_zero]
  by_cases hi : i.1 = i.2
  · simp only [hi,ite_true,Fintype.sum_prod_type,trUnit,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,← Finset.mul_sum,traceless_diag,mul_zero]
  · simp [hi]

theorem traceless_bound : Bound 1 (traceless k) :=
  Bound.projection _ (traceless_adj _) traceless_sq

omit [NeZero k] in
theorem traceless_apply {A : Type*} [AddCommGroup A] [Module ℂ A] (Z : Pair k → A)
    (l : Pair k) : (∑ r, traceless k r l • Z r) = Z l - trUnit l • ∑ i, Z (i,i) := by
  simp only [traceless,Matrix.of_apply,sub_smul,ite_smul,one_smul,zero_smul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  simp [Fintype.sum_prod_type,Finset.smul_sum]


end QuantumSwitch.Accuracy.Optimal.Moderate
