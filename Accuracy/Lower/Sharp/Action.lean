import Accuracy.Lower.Mixed
import Mathlib.Data.Matrix.Block

/-!
# Linear operators on recorded Kraus histories

The visible matrix entries form vectors indexed by the private
register. A known instrument contributes a direct sum, and a query
contributes a tensor factor on which we can mark its private bit.
-/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {K L X Y Z : Type} [Fintype K] [Fintype L] [Fintype Y]

def Acts (A : CMatrix K) (U V : K → Matrix Y X ℂ) : Prop :=
  ∀ x y, A *ᵥ line U x y = line V x y

omit [Fintype Y] in
theorem acts_id [DecidableEq K] (U : K → Matrix Y X ℂ) : Acts 1 U U :=
  fun _ _ => Matrix.one_mulVec _

omit [Fintype Y] in
theorem acts_zero (U : K → Matrix Y X ℂ) : Acts 0 U 0 := by
  intro x y
  rw [zero_mulVec]
  rfl

omit [Fintype Y] in
theorem Acts.add {A B : CMatrix K} {U V W : K → Matrix Y X ℂ}
    (ha : Acts A U V) (hb : Acts B U W) : Acts (A+B) U (V+W) := by
  intro x y
  rw [add_mulVec, ha, hb]
  rfl

theorem Acts.join {A : CMatrix K} {B : CMatrix L} {U V : K → Matrix Z Y ℂ}
    {G H : L → Matrix Y X ℂ} (ha : Acts A U V) (hb : Acts B G H) :
    Acts (A ⊗ₖ B) (joinK U G) (joinK V H) := by
  intro x y
  funext ⟨k,l⟩
  have hu (i : Y) : ∑ k', A k k' * U k' y i = V k y i := congrFun (ha i y) k
  have hg (i : Y) : ∑ l', B l l' * G l' i x = H l i x := congrFun (hb x i) l
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, line,
    joinK, Matrix.mul_apply, Finset.mul_sum]
  simp_rw [← hu, ← hg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k' => ∑ l', A k k' * U k' y i * (B l l' * G l' i x))]
  apply Finset.sum_congr rfl
  intro k' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l' _
  ring

omit [Fintype Y] in
theorem acts_direct {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : ι → Type} [∀ i, Fintype (E i)] (A : ∀ i, CMatrix (E i))
    (U V : ∀ i, E i → Matrix Y X ℂ) (h : ∀ i, Acts (A i) (U i) (V i)) :
    Acts (blockDiagonal' A) (fun k => U k.1 k.2) (fun k => V k.1 k.2) := by
  intro x y
  funext ⟨i,k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    exact congrFun (h i x y) k
  · intro j hj
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]

def markOp (e : Bool) : Op :=
  if e then Matrix.single 1 0 1 else Matrix.single 0 1 1

theorem markOp_adjoint (e : Bool) : (markOp e)ᴴ = markOp (!e) := by
  cases e <;> simp [markOp]

theorem markOp_acts (e : Bool) (R : Register) (W : LocalFamily) :
    Acts (markOp e) (memory R W) (memory R (mark e W)) := by
  intro x y
  funext i
  cases e <;> fin_cases i <;>
    simp [markOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, line, memory, mark]

end QuantumSwitch.Accuracy.Lower.Sharp
