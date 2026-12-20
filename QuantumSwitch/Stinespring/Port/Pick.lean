import QuantumSwitch.Young.Bell.Basic
import QuantumSwitch.Channels.Parallel
import Mathlib.Logic.Equiv.Option

/-!
# Keeping one selected receiver

Discarding all but the selected port after parallel use of a channel is
equivalent to applying the channel on that one port after discarding the
others. We prove the identity for all matrix inputs and rectangular
channels, in particular for a channel that retains its dilation output.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell

noncomputable section

variable {n : ℕ} {T Z : Type}

def pick (T : Type) (r : Fin n) : Words n T ≃ (T × Rest T r) where
  toFun w := (w r, restrict T r w)
  invFun p j := if h : j = r then p.1 else p.2 ⟨j,h⟩
  left_inv := by
    intro w
    funext j
    by_cases h : j = r <;> simp [h, restrict]
  right_inv := by
    intro p
    apply Prod.ext
    · simp
    · funext j
      simp [restrict, j.property]

def fill (r : Fin n) (x : T) (w : Rest T r) : Words n T := (pick T r).symm (x,w)

@[simp] theorem fill_self (r : Fin n) (x : T) (w : Rest T r) : fill r x w r = x := by
  exact congrArg Prod.fst ((pick T r).apply_symm_apply (x,w))

@[simp] theorem fill_rest (r : Fin n) (x : T) (w : Rest T r) (j : {i // i ≠ r}) :
    fill r x w j = w j := by
  exact congrFun (congrArg Prod.snd ((pick T r).apply_symm_apply (x,w))) j

@[simp] theorem restrict_fill (r : Fin n) (x : T) (w : Rest T r) :
    restrict T r (fill r x w) = w :=
  congrArg Prod.snd ((pick T r).apply_symm_apply (x,w))

@[simp] theorem fill_restrict (r : Fin n) (w : Words n T) :
    fill r (w r) (restrict T r w) = w := (pick T r).symm_apply_apply w

theorem prod_split (r : Fin n) (f : Fin n → ℂ) :
    ∏ i, f i = f r * ∏ i : {i // i ≠ r}, f i := by
  rw [← Equiv.prod_comp (Equiv.optionSubtypeNe r) f, Fintype.prod_option]
  rfl

variable [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]

def select (T : Type) [Fintype T] [DecidableEq T] (r : Fin n) :
    Channel (Words n T) T :=
  (Channel.traceOutRight T (Rest T r)).comp (Channel.reindex (pick T r))

theorem select_entry (r : Fin n) (X : CMatrix (Words n T)) (x y : T) :
    (select T r).map X x y = ∑ w : Rest T r, X (fill r x w) (fill r y w) := by
  rw [select, Wires.comp_map, reindex_map]
  rfl

theorem select_single (r : Fin n) (u v : Words n T) :
    (select T r).map (Matrix.single u v 1) =
      if restrict T r u = restrict T r v then Matrix.single (u r) (v r) 1 else 0 := by
  rw [select, Wires.comp_map, reindex_map, Matrix.submatrix_single_equiv]
  ext x y
  change (∑ w : Rest T r, Matrix.single (u r,restrict T r u) (v r,restrict T r v)
    (1 : ℂ) (x,w) (y,w)) = _
  rw [Finset.sum_eq_single (restrict T r u)]
  · by_cases h : restrict T r u = restrict T r v
    · simp [Matrix.single, h]
    · simp [Matrix.single, h, Ne.symm h]
  · intro w _ hw
    simp [Matrix.single, Ne.symm hw]
  · simp

theorem select_parallel_single (A : Channel T Z) (r : Fin n) (u v : Words n T) :
    (select Z r).map ((Words.parallel A n).map (Matrix.single u v 1)) =
      A.map ((select T r).map (Matrix.single u v 1)) := by
  ext x y
  rw [select_entry, select_single]
  simp_rw [Words.parallel_entry, prod_split r, fill_self, fill_rest]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : {j // j ≠ r}) (z : Z) =>
    A.map (Matrix.single (u i) (v i) 1) z z)]
  have h (j : {i // i ≠ r}) :
      (∑ z, A.map (Matrix.single (u j) (v j) 1) z z) =
        if u j = v j then 1 else 0 := by
    refine (A.tracePreserving _).trans ?_
    by_cases huv : u j = v j
    · simp [huv]
    · rw [Matrix.trace_single_eq_of_ne _ _ _ huv, ite_eq_right huv]
  simp_rw [h]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  have hrest : (∀ j : {i // i ≠ r}, u j = v j) ↔ restrict T r u = restrict T r v :=
    funext_iff.symm
  simp only [hrest]
  split <;> simp

theorem select_parallel (A : Channel T Z) (r : Fin n) :
    (select Z r).comp (Words.parallel A n) = A.comp (select T r) :=
  Words.channel_eq_on_units (fun u v => select_parallel_single A r u v)

end

end QuantumSwitch.Port
