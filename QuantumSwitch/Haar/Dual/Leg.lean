import QuantumSwitch.Young.HookContent
import QuantumSwitch.Young.Bell.Cosets

/-!
# A distinguished last letter, written as the first matrix factor
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

abbrev Space (T : Type) (n : ℕ) := T × Words n T

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def leg : CMatrix (Words (n+1) T) ≃ₐ[ℂ] CMatrix (Space T n) :=
  Matrix.reindexAlgEquiv ℂ ℂ (splitEnd T n)

def snoc (x : T) (w : Words n T) : Words (n+1) T := (splitEnd T n).symm (x,w)

theorem leg_apply (M : CMatrix (Words (n+1) T)) (a b : T) (x y : Words n T) :
    leg M (a,x) (b,y) = M (snoc a x) (snoc b y) := rfl

theorem leg_star (M : CMatrix (Words (n+1) T)) : leg Mᴴ = (leg M)ᴴ := rfl

theorem leg_trace (M : CMatrix (Words (n+1) T)) : (leg M).trace = M.trace :=
  Equiv.sum_comp (splitEnd T n).symm (fun x => M x x)

omit [Fintype T] [DecidableEq T] in
@[simp] theorem snoc_last (a : T) (x : Words n T) :
    snoc a x (Fin.last n) = a := by
  have h := (splitEnd T n).apply_symm_apply (a,x)
  rw [splitEnd_apply] at h
  exact congrArg Prod.fst h

omit [Fintype T] [DecidableEq T] in
@[simp] theorem snoc_cast (a : T) (x : Words n T) (i : Fin n) :
    snoc a x i.castSucc = x i := by
  have h := (splitEnd T n).apply_symm_apply (a,x)
  rw [splitEnd_apply] at h
  exact congrFun (congrArg Prod.snd h) i

omit [Fintype T] [DecidableEq T] in
theorem snoc_inj {a b : T} {x y : Words n T} :
    snoc a x = snoc b y ↔ a = b ∧ x = y := by
  simp [snoc]

omit [Fintype T] [DecidableEq T] in
theorem snoc_fix (a : T) (x : Words n T) (g : Perm (Fin n)) :
    snoc a x ∘ fixLast n g = snoc a (x ∘ g) := by
  ext i
  induction i using Fin.lastCases <;> simp

omit [Fintype T] [DecidableEq T] in
theorem snoc_shift (a : T) (x : Words n T) (i : Fin n) :
    snoc a x ∘ shift i.castSucc = snoc (x i) (Function.update x i a) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j =>
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.comp_apply, shift, Equiv.swap_apply_of_ne_of_ne
        j.castSucc_lt_last.ne (Fin.castSucc_injective _ |>.ne h)]
      simp [h]

theorem leg_fix (g : Perm (Fin n)) :
    leg (wires T (n+1) (fixLast n g)) = (1 : CMatrix T) ⊗ₖ wires T n g := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [leg_apply, wires_apply, show (fixLast n g).symm = fixLast n g.symm from
    (map_inv (fixLast n) g).symm, snoc_fix]
  by_cases h : a = b <;> simp [snoc_inj, wires_apply, h]

theorem leg_shift (i : Fin n) (a b : T) (x y : Words n T) :
    leg (wires T (n+1) (shift i.castSucc)) (a,x) (b,y) =
      if a = y i ∧ x = Function.update y i b then 1 else 0 := by
  rw [leg_apply, wires_apply, show (shift i.castSucc).symm = shift i.castSucc from rfl,
    snoc_shift]
  simp only [snoc_inj]

theorem leg_index (g : Perm (Fin (n+1))) :
    leg (wires T (n+1) g) =
      leg (wires T (n+1) (shift (g (Fin.last n)))) *
        ((1 : CMatrix T) ⊗ₖ wires T n (occupied g (Fin.last n))) := by
  have he := shift_occupied g (Fin.last n)
  rw [shift_last, mul_one] at he
  rw [← leg_fix, ← map_mul, ← map_mul, he]

theorem shift_trace (i : Fin n) (A : CMatrix (Words n T)) :
    (leg (wires T (n+1) (shift i.castSucc)) * ((1 : CMatrix T) ⊗ₖ A)).trace =
      A.trace := by
  have h (a : T) (x : Words n T) :
      (leg (wires T (n+1) (shift i.castSucc)) * ((1 : CMatrix T) ⊗ₖ A)) (a,x) (a,x) =
      if a = x i then A x x else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
    have he (y : Words n T) : leg (wires T (n+1) (shift i.castSucc)) (a,x) (a,y) =
        if a = x i ∧ y = Function.update x i a then 1 else 0 := by
      have hg := congrArg (fun M => leg M (a,y) (a,x))
        (wires_unitary T (n+1) (shift i.castSucc))
      rw [leg_star, Matrix.conjTranspose_apply,
        show (shift i.castSucc)⁻¹ = shift i.castSucc from rfl, leg_shift i a a y x] at hg
      rw [← star_star (leg _ (a,x) _), hg]
      simp [apply_ite]
    simp only [he]
    by_cases ha : a = x i <;> simp [ha, ite_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h]
  rw [sum_comm]
  simp

end QuantumSwitch.Haar.Dual
