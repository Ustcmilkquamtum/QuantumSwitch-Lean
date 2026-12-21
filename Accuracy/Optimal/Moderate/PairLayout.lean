import Accuracy.Optimal.Moderate.Collective
import Paper.Lower.Reverse.Sites

/-!
# Pairing two disjoint links into a single Bell test

A relabeling allows a different choice of the second spectator without
changing the coordinates in the list of pairs.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {S T G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]

def unpair (x : S → T × T) : S ⊕ S → T :=
  Sum.elim (fun i => (x i).1) (fun i => (x i).2)

def pairLayout (p : Perm (S ⊕ S)) :
    ((S → T × T) × G) ≃ (((S ⊕ S) → T) × G) where
  toFun z := (unpair z.1 ∘ p.symm,z.2)
  invFun z := (fun i => (z.1 (p (.inl i)),z.1 (p (.inr i))),z.2)
  left_inv z := by simp [unpair]
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    cases i <;> simp [unpair]

def group (p : Perm (S ⊕ S)) : Vec (S ⊕ S) T G ≃ₗ[ℂ] Vec S (T × T) G where
  toFun v := v ∘ pairLayout p
  invFun v := v ∘ (pairLayout p).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext z; simp
  right_inv v := by funext z; simp

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem group_apply (p : Perm (S ⊕ S)) (v : Vec (S ⊕ S) T G) (x : S → T × T) (g : G) :
    group p v (x,g) = v (unpair x ∘ p.symm,g) := rfl

omit [DecidableEq T] in
@[simp] theorem group_weight [Fintype S] [Fintype G]
    (p : Perm (S ⊕ S)) (v : Vec (S ⊕ S) T G) : weight (group p v) = weight v :=
  Equiv.sum_comp (pairLayout p) (fun z => ‖v z‖^2)

omit [Fintype T] [DecidableEq T] in
theorem unpair_update (p : Perm (S ⊕ S)) (x : S → T × T) (i : S) (a b : T) :
    unpair (update x i (a,b)) ∘ p.symm =
      update (update (unpair x ∘ p.symm) (p (.inl i)) a) (p (.inr i)) b := by
  funext z
  obtain ⟨z,rfl⟩ := p.surjective z
  cases z with
  | inl j =>
    by_cases h : j = i <;> simp [unpair,h,Function.update_apply]
  | inr j =>
    by_cases h : j = i <;> simp [unpair,h,Function.update_apply]

omit [Fintype T] in
theorem group_cell (p : Perm (S ⊕ S)) (i : S) (a b : T × T) (v : Vec (S ⊕ S) T G) :
    cell i a b (group p v) =
      group p (cell (p (.inl i)) a.1 b.1 (cell (p (.inr i)) a.2 b.2 v)) := by
  funext ⟨x,g⟩
  rcases b with ⟨b,d⟩
  by_cases ha : x i = a
  · simp only [cell_apply,group_apply,unpair_update,ha,ite_true]
    simp [ha,unpair]
  · have h : ¬ ((x i).1 = a.1 ∧ (x i).2 = a.2) := fun e => ha (Prod.ext e.1 e.2)
    simp [cell_apply,group_apply,ha,unpair,← ite_and,h]

theorem group_link (p : Perm (S ⊕ S)) (i j : S) (v : Vec (S ⊕ S) T G) :
    link i j (group p v) = group p
      (link (p (.inl i)) (p (.inl j)) (link (p (.inr i)) (p (.inr j)) v)) := by
  have hij : p (.inr i) ≠ p (.inl j) := by simp
  simp only [link_eq, group_cell, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul,mul_inv,map_smul,map_sum,Finset.smul_sum,cell_comm hij,smul_smul]
  conv => lhs; rw [Finset.sum_comm]; arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem group_site_left (p : Perm (S ⊕ S)) (i : S) (M : CMatrix T)
    (v : Vec (S ⊕ S) T G) :
    (site i).act (M ⊗ₖ (1 : CMatrix T)) (group p v) =
      group p ((site (p (.inl i))).act M v) := by
  funext ⟨x,g⟩
  simp [Block.act_apply,site,Fintype.sum_prod_type,group_apply,Matrix.one_apply,
    mul_ite,ite_mul,unpair_update]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh : update (unpair x ∘ p.symm) (p (.inl i)) a (p (.inr i)) = (x i).2 := by
    simp [unpair]
  rw [← hh,update_eq_self]
  simp [unpair]

theorem group_site_right (p : Perm (S ⊕ S)) (i : S) (M : CMatrix T)
    (v : Vec (S ⊕ S) T G) :
    (site i).act ((1 : CMatrix T) ⊗ₖ M) (group p v) =
      group p ((site (p (.inr i))).act M v) := by
  funext ⟨x,g⟩
  simp [Block.act_apply,site,Fintype.sum_prod_type,group_apply,Matrix.one_apply,
    ite_mul,unpair_update]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh : (unpair x ∘ p.symm) (p (.inl i)) = (x i).1 := by simp [unpair]
  rw [← hh,update_eq_self]
  simp [unpair]

end QuantumSwitch.Accuracy.Optimal.Moderate
