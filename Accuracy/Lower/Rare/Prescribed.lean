import Accuracy.Lower.Rare.ClassicalTail
import Accuracy.Lower.Frame.RecordOp

/-!
# Activation estimates on arbitrary histories

The diagonal projection at a prescribed time acts only on its private
record. Thus after conditioning on any prescribed earlier times, the
remaining vector still has the original, isometric suffix.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Function
open QuantumSwitch.Accuracy.Lower.Frame

variable {n : ℕ} {T X Y : Register} {E Z : Type}
  [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
  {C : Comb T X Y n} {b : Base T E n} {v : Space C E Z → ℂ}
  (f : E → Bool)

def atTimes (f : E → Bool) (h : Fin n → E) :=
  Finset.univ.filter fun i => f (h i) = true

def filterTimes (D : Finset (Fin n)) (v : Space C E Z → ℂ) : Space C E Z → ℂ :=
  fun z => if D ⊆ atTimes f z.2.1 then v z else 0

def accept : CMatrix E := Matrix.diagonal fun e => if f e then 1 else 0

def selectOps (A : E → CMatrix T) := fun e => if f e then A e else 0

theorem accept_update (i : Fin n) (D : Finset (Fin n)) (v : Space C E Z → ℂ) :
    filterTimes f (insert i D) v =
      recordOp C Z i (accept f) (filterTimes f D v) := by
  funext ⟨r,h,k,y⟩
  rw [recordOp_apply,Finset.sum_eq_single (h i)]
  · simp [filterTimes,accept,Finset.insert_subset_iff,atTimes,ite_and,ite_mul]
    split_ifs <;> rfl
  · intro a _ ha
    simp [accept,Ne.symm ha]
  · simp

omit [Fintype Z] [DecidableEq Z] in
theorem select_change (A : E → CMatrix T) :
    changeRecord (T := T) (accept f) A = selectOps f A := by
  funext e
  simp [changeRecord,accept,selectOps,Matrix.diagonal_apply,ite_smul]

theorem earlier {i : Fin n} (hv : v ∈ sector C Z (b.before 0))
    {D : Finset (Fin n)} (h : ∀ j ∈ D, j < i) :
    filterTimes f D v ∈ sector C Z (b.before i.val) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [show filterTimes f ∅ v = v by funext z; simp [filterTimes]]
    exact sector_mono (fun _ ha j _ => ha j (Nat.zero_le _)) hv
  | @insert j D hj ih =>
    rw [accept_update]
    exact recordOp_before (h j (Finset.mem_insert_self _ _)) _
      (ih (fun s hs => h s (Finset.mem_insert_of_mem hs)))

theorem filter_pair {i : Fin n} (hv : v ∈ sector C Z (b.before i.val)) :
    (recordOp C Z i (accept f) v,v) ∈ replacement C Z b i (selectOps f (b.family i)) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨A,hA,r,x,rfl⟩ := hv
    rw [recordOp_atom,hA i le_rfl,select_change]
    exact replacement_atom hA r x _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

variable [Nonempty E] {p : ℝ}

def ConditionalBound (b : Base T E n) (p : ℝ) : Prop :=
  ∀ i, Bound p (rowTable (T := T) (fun _ : Unit => selectOps f (b.family i)))

theorem prescribed (hv : v ∈ sector C Z (b.before 0)) (hp : 0 ≤ p)
    (hb : ConditionalBound f b p) (D : Finset (Fin n)) :
    weight (filterTimes f D v) ≤ p^D.card * weight v := by
  induction D using Finset.induction_on_max with
  | empty => simp [show filterTimes f ∅ v = v by funext z; simp [filterTimes]]
  | insert i D h ih =>
    have hn : i ∉ D := fun hi => lt_irrefl _ (h i hi)
    rw [accept_update,Finset.card_insert_of_notMem hn,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hp)
    have he := row_estimate (u := fun _ : Unit => recordOp C Z i (accept f) (filterTimes f D v))
      (v := fun _ => filterTimes f D v) (hb i)
      (fun _ => filter_pair f (earlier f hv h))
    simpa only [Fintype.sum_unique] using he

theorem activation_tail (hv : v ∈ sector C Z (b.before 0)) (hw : weight v = 1)
    (hp : 0 ≤ p) (hb : ConditionalBound f b p) {m : ℕ} (hm : 0 < m)
    (hn : 16*n*p ≤ m) :
    (∑ z : Space C E Z, if m < (atTimes f z.2.1).card then ‖v z‖^2 else 0) ≤
      ((4:ℝ)⁻¹)^m := by
  refine subset_tail (fun z : Space C E Z => atTimes f z.2.1) (fun z => ‖v z‖^2)
    (fun _ => sq_nonneg _) hm hn ?_ hp
  intro D
  have ht := prescribed f hv hp hb D
  rw [hw,mul_one,weight] at ht
  refine le_trans (le_of_eq ?_) ht
  apply Finset.sum_congr rfl
  intro z _
  unfold filterTimes
  split <;> simp

end QuantumSwitch.Accuracy.Lower.Rare
