import Accuracy.Lower.Frame.Orthogonal

/-!
# Operations on a spectator and one private record

A mark is applied after the entire circuit. Multilinearity in a single
physical filling moves it back to that query. Thus a mark at an earlier
time preserves each later last-change subspace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Kronecker
open Function

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S]

private theorem tail_zero {Z : Type} (A : Fin (n+1) → Z) (b : Z) :
    (fun j : Fin n => update A 0 b j.succ) = fun j => A j.succ := by
  funext j
  exact Function.update_of_ne (Fin.succ_ne_zero _) _ _

private theorem tail_update {Z : Type} (A : Fin (n+1) → Z) (s : Fin n) (b : Z) :
    (fun j : Fin n => update A s.succ b j.succ) = update (fun j => A j.succ) s b := by
  funext j
  by_cases hj : j = s
  · subst j
    simp
  · simp [hj]

theorem amp_linear (c : Comb T X Y n) (A : Fin n → CMatrix T) (s : Fin n) (k : c.env)
    (B D : CMatrix T) (z : ℂ) :
    c.amp (update A s (B + z • D)) k =
      c.amp (update A s B) k + z • c.amp (update A s D) k := by
  induction c with
  | finish _ _ _ => exact Fin.elim0 s
  | step R U hu c ih =>
    cases s using Fin.cases with
    | zero =>
      simp only [Comb.amp, tail_zero, Function.update_self, Matrix.add_kronecker,
        Matrix.smul_kronecker, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
    | succ s =>
      have he := ih (fun j => A j.succ) s k
      simp only [Comb.amp, tail_update, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _)),
        he, Matrix.add_mul, Matrix.smul_mul]

def slotMap (c : Comb T X Y n) (A : Fin n → CMatrix T) (s : Fin n) (k : c.env) :
    CMatrix T →ₗ[ℂ] Matrix Y X ℂ where
  toFun B := c.amp (update A s B) k
  map_add' B D := by simpa using amp_linear c A s k B D 1
  map_smul' z B := by
    have hz : c.amp (update A s 0) k = 0 := by
      have h := amp_linear c A s k 0 0 1
      simpa using h
    simpa [hz] using amp_linear c A s k 0 B z

/-- Transform one list of Kraus coordinates by a linear map. -/
def changeRecord (M : CMatrix E) (A : E → CMatrix T) : E → CMatrix T :=
  fun e => ∑ i, M e i • A i

theorem lines_change (c : Comb T X Y n) (A : Family T E n) (s : Fin n)
    (M : CMatrix E) (h : Fin n → E) (k : c.env) :
    lines c (update A s (changeRecord M (A s))) h k =
      ∑ i, M (h s) i • lines c A (update h s i) k := by
  let U j := A j (h j)
  have hx : (fun j => update A s (changeRecord M (A s)) j (h j)) =
      update U s (changeRecord M (A s) (h s)) := by
    funext j
    by_cases hj : j = s <;> simp [hj, U]
  have hy (i : E) : (fun j => A j (update h s i j)) = update U s (A s i) := by
    funext j
    by_cases hj : j = s <;> simp [hj, U]
  simp only [lines, hx, hy]
  change slotMap c U s k (changeRecord M (A s) (h s)) =
    ∑ i, M (h s) i • slotMap c U s k (A s i)
  simp only [changeRecord, map_sum, map_smul]

/-- A linear operation involving the spectator and a single record. -/
def touch (c : Comb T X Y n) (s : Fin n) (M : Matrix (S × E) (R × E) ℂ) :
    (Space c E R → ℂ) →ₗ[ℂ] (Space c E S → ℂ) where
  toFun v z := ∑ i : R × E, M (z.1,z.2.1 s) i * v (i.1,update z.2.1 s i.2,z.2.2)
  map_add' v w := by
    funext z
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext z
    simp [Finset.mul_sum, mul_left_comm]

def corner (M : Matrix (S × E) (R × E) ℂ) (a : S) (r : R) : CMatrix E :=
  Matrix.of fun i j => M (a,i) (r,j)

theorem touch_atom (c : Comb T X Y n) (s : Fin n) (M : Matrix (S × E) (R × E) ℂ)
    (A : Family T E n) (r : R) (x : X) :
    touch c s M (atom c A r x) =
      ∑ a, atom c (update A s (changeRecord (corner M a r) (A s))) a x := by
  funext z
  simp [touch, atom, Fintype.sum_prod_type, lines_change, corner, Matrix.sum_apply]

variable {c : Comb T X Y n} {p q : Family T E n → Prop} {v : Space c E R → ℂ}

theorem touch_mem (s : Fin n) (M : Matrix (S × E) (R × E) ℂ)
    (h : v ∈ sector c R p)
    (hs : ∀ A, p A → ∀ a r, q (update A s (changeRecord (corner M a r) (A s)))) :
    touch c s M v ∈ sector c S q := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨A,hA,r,x,rfl⟩
    rw [touch_atom]
    exact Submodule.sum_mem _ (fun a _ => atom_mem (hs A hA a r) _ _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

namespace Base

variable {b : Base T E n} {s t : Fin n}

theorem touch_before (ht : s < t) (M : Matrix (S × E) (R × E) ℂ)
    (hv : v ∈ sector c R (b.before t.val)) :
    touch c s M v ∈ sector c S (b.before t.val) := by
  refine touch_mem s M hv ?_
  intro A hA a r j hj
  rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le ht hj)), hA j hj]

theorem touch_last (ht : s < t) (M : Matrix (S × E) (R × E) ℂ)
    (hv : v ∈ sector c R (b.last t)) : touch c s M v ∈ sector c S (b.last t) := by
  refine touch_mem s M hv ?_
  intro A hA a r
  constructor
  · intro j hj
    rw [Function.update_of_ne (ne_of_gt (lt_trans ht hj)), hA.1 j hj]
  · rw [Function.update_of_ne (ne_of_gt ht), hA.2]

theorem touch_new (M : Matrix (S × E) (R × E) ℂ)
    (hv : v ∈ sector c R (b.before s.val))
    (hz : ∀ a r, innerStep (b.family s) (changeRecord (corner M a r) (b.family s)) = 0) :
    touch c s M v ∈ sector c S (b.last s) := by
  refine touch_mem s M hv ?_
  intro A hA a r
  constructor
  · intro j hj
    rw [Function.update_of_ne (show j ≠ s from ne_of_gt hj), hA j (Nat.le_of_succ_le hj)]
  · rw [Function.update_self, hA s le_rfl, hz]

end Base
end QuantumSwitch.Accuracy.Lower.Frame
