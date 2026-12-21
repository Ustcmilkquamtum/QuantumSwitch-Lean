import Accuracy.Optimal.Moderate.Hereditary

/-! # Port operations on disjoint lists and permutations of the remaining wires -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {m n h g k : ℕ} {S T G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
  {I J : Finset (Fin n)} {s t : Fin n}

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem overwrite_twice (e : Fin m ↪ S) (f : Fin n ↪ S) (hd : ∀ i j, e i ≠ f j)
    (x : S → T) (y : Words m T) (z : Words n T) :
    overwrite e (overwrite f x z) y = overwrite f (overwrite e x y) z := by
  funext s
  by_cases h : ∃ i, e i = s
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in,overwrite_out f (fun j => (hd i j).symm),overwrite_in]
  rw [overwrite_out e (not_exists.mp h)]
  by_cases h' : ∃ i, f i = s
  · obtain ⟨i,rfl⟩ := h'
    rw [overwrite_in,overwrite_in]
  rw [overwrite_out f (not_exists.mp h'),overwrite_out f (not_exists.mp h'),
    overwrite_out e (not_exists.mp h)]

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem overwrite_restrict (e : Fin m ↪ S) (f : Fin n ↪ S) (hd : ∀ i j, e i ≠ f j)
    (x : S → T) (y : Words n T) :
    overwrite f x y ∘ e = x ∘ e :=
  funext fun i => overwrite_out f (fun j => (hd i j).symm) x y

omit [DecidableEq S] [DecidableEq T] in
theorem ports_independent (e : Fin m ↪ S) (f : Fin n ↪ S) (hd : ∀ i j, e i ≠ f j)
    (M : CMatrix (Words m T)) (N : CMatrix (Words n T)) (v : Vec S T G) :
    (ports e).act M ((ports f).act N v) = (ports f).act N ((ports e).act M v) := by
  funext ⟨x,g⟩
  have hd' (i j) := (hd j i).symm
  simp only [Block.act_apply, ports,overwrite_twice e f hd,overwrite_restrict e f hd,
    overwrite_restrict f e hd',Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem y_rows_independent (hd : Disjoint I J) (h g : ℕ) (u : Wave n T G) :
    row (ys I) h (row (ys J) g u) = row (ys J) g (row (ys I) h u) := by
  refine ports_independent _ _ ?_ _ _ _
  intro i j hij
  have he : inside I i = inside J j := by simpa [ys,half] using hij
  exact Finset.disjoint_left.mp hd (inside_mem I i) (he.symm ▸ inside_mem J j)

def rewire (p : Perm S) : Module.End ℂ (Vec S T G) where
  toFun v z := v (z.1 ∘ p,z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem rewire_apply (p : Perm S) (u : Vec S T G) (x : S → T) (g : G) :
    rewire p u (x,g) = u (x ∘ p,g) := rfl

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem rewire_restore (p : Perm S) (v : Vec S T G) :
    rewire p⁻¹ (rewire p v) = v := by
  funext ⟨x,g⟩
  simp [rewire_apply,Function.comp_def]

omit [DecidableEq T] in
theorem rewire_overlap [Fintype S] [Fintype G] (p : Perm S) (u v : Vec S T G) :
    overlap (rewire p u) (rewire p v) = overlap u v :=
  ((Equiv.arrowCongr p.symm (Equiv.refl T)).prodCongr (Equiv.refl G)).sum_comp
    (fun x => conj (u x) * v x)

omit [DecidableEq T] in
theorem rewire_weight [Fintype S] [Fintype G] (p : Perm S) (v : Vec S T G) :
    weight (rewire p v) = weight v := by
  apply Complex.ofReal_injective
  rw [← overlap_self,← overlap_self,rewire_overlap]

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem overwrite_fixed (e : Fin n ↪ S) (p : Perm S) (hp : ∀ i, p (e i) = e i)
    (x : S → T) (y : Words n T) : overwrite e (x ∘ p) y = overwrite e x y ∘ p := by
  funext s
  by_cases h : ∃ i, e i = s
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in,Function.comp_apply,hp,overwrite_in]
  rw [overwrite_out e (not_exists.mp h),Function.comp_apply,Function.comp_apply,
    overwrite_out e (fun i hi => h ⟨i,p.injective ((hp i).trans hi)⟩)]

omit [DecidableEq S] [DecidableEq T] in
theorem ports_rewire (e : Fin n ↪ S) (p : Perm S) (hp : ∀ i, p (e i) = e i)
    (M : CMatrix (Words n T)) (v : Vec S T G) :
    (ports e).act M (rewire p v) = rewire p ((ports e).act M v) := by
  funext ⟨x,g⟩
  have he : (x ∘ p) ∘ e = x ∘ e := by funext i; simp [hp]
  simp only [Block.act_apply,ports,rewire_apply,he,overwrite_fixed e p hp]


end QuantumSwitch.Accuracy.Optimal.Moderate
