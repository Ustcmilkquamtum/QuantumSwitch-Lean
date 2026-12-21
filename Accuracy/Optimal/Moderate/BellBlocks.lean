import Accuracy.Optimal.Moderate.PieceSum
import QuantumSwitch.Young.Bell.Output

/-!
# The spectator blocks of the collective Bell operator

After removing the Bell normalization, each block is a sum of matrix
units on the list. Compressing the spectator transposes the compression
on each occupied list coordinate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Young Shared Equiv Lower Lower.Frame
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} {T D : Type}
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

open Young.Bell

omit [Fintype T] in
theorem localUnit_entry (i : Fin n) (M : CMatrix T) (x y : Words n T) :
    localUnit i M x y =
      if Bell.restrict T i x = Bell.restrict T i y then M (x i) (y i) else 0 := by
  rw [localUnit,Words.tensor_entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ite_eq_left rfl]
  by_cases h : Bell.restrict T i x = Bell.restrict T i y
  · rw [ite_eq_left h,Finset.prod_eq_one,mul_one]
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    have he : x j = y j := congrFun h ⟨j,hj'⟩
    rw [ite_eq_right hj',Matrix.one_apply,ite_eq_left he]
  · rw [ite_eq_right h]
    obtain ⟨⟨j,hj⟩,he⟩ := Function.ne_iff.mp h
    have ht : x j ≠ y j := he
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),mul_zero]
    rw [ite_eq_right hj,Matrix.one_apply,ite_eq_right ht]

def collective (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    CMatrix (T × Words n T) := (Fintype.card T : ℂ) • Γ T n

theorem collective_entry [Nonempty T] (a b : T) (x y : Words n T) :
    collective T n (a,x) (b,y) = allUnits n (Matrix.single a b 1) x y := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  have hn : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [collective,Γ,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum,
    allUnits,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem
    (Bell.restrict T i x) (Finset.mem_univ _),localUnit_entry,Matrix.conjTranspose_apply]
  · by_cases h : Bell.restrict T i x = Bell.restrict T i y <;>
      by_cases ha : a = x i <;> by_cases hb : b = y i <;>
        simp [h,Ne.symm,ha,hb,eq_comm,← pow_two,inv_pow,hs,hn]
  · intro w _ hw
    simp [Ne.symm hw]

theorem collective_embed [Nonempty T] (A : Matrix D T ℂ) (a b : D) (x y : Words n T) :
    let L := Aᵀ ⊗ₖ (1 : CMatrix (Words n T))
    (Lᴴ * collective T n * L) (a,x) (b,y) =
      allUnits n (Aᴴ * Matrix.single a b (1:ℂ) * A) x y := by
  intro L
  have he : (Lᴴ * collective T n * L) (a,x) (b,y) =
      ∑ v, (∑ u, conj (A a u) * collective T n (u,x) (v,y)) * A b v := by
    simp [L,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]
  rw [he]
  simp only [collective_entry,allUnits,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  conv => lhs; arg 2; ext v; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Bell.restrict T i x = Bell.restrict T i y
  · simp [localUnit_entry,h, Matrix.single_apply,Matrix.mul_apply,ite_mul,mul_ite,ite_and]
  · simp [localUnit_entry,h]

omit [Fintype T] [DecidableEq T] in
theorem collective_piece [Nonempty D] {m : ℕ} (P : Matrix (Words m D) (Words n T) ℂ)
    (a b : D) (x y : Words n T) :
    let L := (1 : CMatrix D) ⊗ₖ P
    (Lᴴ * collective D m * L) (a,x) (b,y) =
      (Pᴴ * allUnits m (Matrix.single a b 1) * P) x y := by
  intro L
  simp [L,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ),collective_entry]

theorem collective_pullback [Nonempty T] [Nonempty D] {A : Matrix D T ℂ} {B : CMatrix T}
    (h : Aᴴ * A + Bᴴ * B = 1) :
    let L := Aᵀ ⊗ₖ (1 : CMatrix (Words n T))
    Lᴴ * collective T n * L = ∑ w : Words n (Option T),
      let K := (1 : CMatrix D) ⊗ₖ piece A B w
      Kᴴ * collective D (chosen w).card * K := by
  intro L
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [L,collective_embed,Matrix.sum_apply,collective_piece]
  rw [← Matrix.sum_apply,piece_sum_units h]

end QuantumSwitch.Accuracy.Optimal.Moderate
