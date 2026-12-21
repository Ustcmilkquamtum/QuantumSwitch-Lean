import Accuracy.Optimal.Precision.StageRun

/-!
# Splitting ordered sums at the changed call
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

namespace OrderSplit

variable {q : ℕ} {Y : Type} [AddCommMonoid Y]

theorem after (s : Fin q) (f : Fin q → Y) :
    ∑ i, f i = (∑ i ∈ Finset.Iic s, f i) + ∑ i ∈ Finset.Ioi s, f i := by
  have hl : Finset.Iic s = Finset.univ.filter (fun i => i ≤ s) := by ext; simp
  have hr : Finset.Ioi s = Finset.univ.filter (fun i => ¬ i ≤ s) := by ext; simp
  rw [hl,hr,Finset.sum_filter_add_sum_filter_not]

theorem before (s : Fin q) (f : Fin q → Y) :
    ∑ i, f i = (∑ i ∈ Finset.Iio s, f i) + ∑ i ∈ Finset.Ici s, f i := by
  have hl : Finset.Iio s = Finset.univ.filter (fun i => i < s) := by ext; simp
  have hr : Finset.Ici s = Finset.univ.filter (fun i => ¬ i < s) := by ext; simp
  rw [hl,hr,Finset.sum_filter_add_sum_filter_not]

theorem all (s : Fin q) (f : Fin q → Y) :
    ∑ i, f i = (∑ i ∈ Finset.Iio s, f i) + f s + ∑ i ∈ Finset.Ioi s, f i := by
  have h : Finset.Iic s = insert s (Finset.Iio s) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [after s f,h,Finset.sum_insert (by simp),add_comm (f s)]

theorem swap (f : Fin q → Fin q → Y) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f i j) = ∑ j, ∑ i ∈ Finset.Iio j, f i j := by
  have hl (i : Fin q) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext; simp
  have hr (j : Fin q) : Finset.Iio j = Finset.univ.filter (fun i => i < j) := by ext; simp
  simp only [hl,hr,Finset.sum_filter]
  exact Finset.sum_comm

theorem swap_le (f : Fin q → Fin q → Y) :
    (∑ i, ∑ j ∈ Finset.Iic i, f i j) = ∑ j, ∑ i ∈ Finset.Ici j, f i j := by
  have hl (i : Fin q) : Finset.Iic i = Finset.univ.filter (fun j => j ≤ i) := by ext; simp
  have hr (j : Fin q) : Finset.Ici j = Finset.univ.filter (fun i => j ≤ i) := by ext; simp
  simp only [hl,hr,Finset.sum_filter]
  exact Finset.sum_comm

end OrderSplit

end QuantumSwitch.Accuracy.Optimal.Precision
