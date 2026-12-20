import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Jucys–Murphy operators and adjacent transpositions

The numbering starts at zero. The relations hold in every representation,
including tensor permutations with fewer letters than tensor factors.
-/

open Equiv
open scoped Function
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {R : Type*} [Ring R] (ρ : Perm (Fin n) →* R)

def S (i j : Fin n) : R := ρ (swap i j)

def X (i : Fin n) : R := ∑ j ∈ Finset.Iio i, S ρ i j

def Ω : R := ∑ i, X ρ i

theorem S_comm (i j : Fin n) : S ρ i j = S ρ j i := by rw [S, S, swap_comm]

@[simp] theorem S_sq (i j : Fin n) : S ρ i j * S ρ i j = 1 := by
  rw [S, ← map_mul, swap_mul_self, map_one]

theorem perm_S (σ : Perm (Fin n)) (i j : Fin n) :
    ρ σ * S ρ i j = S ρ (σ i) (σ j) * ρ σ := by
  rw [S, S, ← map_mul, mul_swap_eq_swap_mul, map_mul]

theorem S_braid {i j k : Fin n} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k) :
    S ρ i j * S ρ j k * S ρ i j = S ρ j k * S ρ i j * S ρ j k := by
  have h₁ := perm_S ρ (swap i j) j k
  have h₂ := perm_S ρ (swap j k) i j
  rw [swap_apply_right, swap_apply_of_ne_of_ne hk.symm hj.symm] at h₁
  rw [swap_apply_left, swap_apply_of_ne_of_ne hi hk] at h₂
  change S ρ i j * S ρ j k = S ρ i k * S ρ i j at h₁
  change S ρ j k * S ρ i j = S ρ i k * S ρ j k at h₂
  rw [h₁, h₂, mul_assoc, S_sq, mul_assoc, S_sq]

theorem X_first {i : Fin n} (h : i.val = 0) : X ρ i = 0 := by
  have : Finset.Iio i = ∅ := by ext j; simp; omega
  rw [X, this, Finset.sum_empty]

theorem perm_X {σ : Perm (Fin n)} {i : Fin n} (hf : σ i = i)
    (hl : ∀ j, j < i ↔ σ j < i) : Commute (ρ σ) (X ρ i) := by
  unfold Commute SemiconjBy X
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σ (fun j => by simpa using hl j) (fun j _ => ?_)
  rw [perm_S, hf]

theorem S_X {i j k : Fin n} (h : i < k ∧ j < k ∨ k < i ∧ k < j) :
    Commute (S ρ i j) (X ρ k) := by
  apply perm_X
  · exact swap_apply_of_ne_of_ne (by omega) (by omega)
  intro l
  rw [swap_apply_def]
  split_ifs <;> omega

theorem X_comm_of_lt {i j : Fin n} (h : i < j) : Commute (X ρ i) (X ρ j) := by
  unfold Commute SemiconjBy
  rw [X, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => (S_X ρ (.inl ⟨h,(Finset.mem_Iio.mp hk).trans h⟩)).eq

theorem X_comm (i j : Fin n) : Commute (X ρ i) (X ρ j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact X_comm_of_lt ρ h
  · exact Commute.refl _
  · exact (X_comm_of_lt ρ h).symm

theorem adjacent {i j : Fin n} (h : i.val + 1 = j.val) :
    X ρ j * S ρ i j = 1 + S ρ i j * X ρ i := by
  have hs : Finset.Iio j = insert i (Finset.Iio i) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Iio]
    omega
  rw [X, hs, Finset.sum_insert (by simp), S_comm ρ j i, add_mul, S_sq, X,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have : k < i := Finset.mem_Iio.mp hk
  have he := perm_S ρ (swap i j) i k
  rw [swap_apply_left, swap_apply_of_ne_of_ne this.ne (by omega)] at he
  exact he.symm

theorem adjacent' {i j : Fin n} (h : i.val + 1 = j.val) :
    S ρ i j * X ρ j = 1 + X ρ i * S ρ i j := by
  have e := congrArg (fun z => S ρ i j * z * S ρ i j) (adjacent ρ h)
  simp only [mul_assoc, S_sq, mul_one, mul_add, add_mul, ← mul_assoc (S ρ i j) (S ρ i j),
    one_mul] at e
  exact e

theorem adjacent_other {i j k : Fin n} (h : i.val + 1 = j.val)
    (hi : k ≠ i) (hj : k ≠ j) : Commute (S ρ i j) (X ρ k) :=
  S_X ρ (by omega)

end QuantumSwitch.Young
