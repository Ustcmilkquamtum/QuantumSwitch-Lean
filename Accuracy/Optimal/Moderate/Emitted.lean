import Accuracy.Optimal.Moderate.Lanes

/-! # Persistence of the joint trace law under the captured-coordinate operations -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

variable [NeZero k] {U V : Batch C A} {d : Bit} {G : Geometry k}

def col (C : Protocol k n) (A : Type) (s : Fin n)
    (x : Pairs n k) (a : A) (l : Fin k) : Batch C A →ₗ[ℂ] Fin k → State C where
  toFun U i := entry U (update x s (l,i)) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def emitted (C : Protocol k n) (A : Type) (b : Base (Wire k) (Private k) n)
    (s : Fin n) (G : Geometry k) (d : Bit) : Submodule ℂ (Batch C A) where
  carrier := {U | ∀ x a l, col C A s x a l U ∈ lane C b s G d}
  zero_mem' _ _ _ := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' {_ _} h e x a l := by rw [map_add]; exact Submodule.add_mem _ (h x a l) (e x a l)
  smul_mem' z _ h x a l := by rw [map_smul]; exact Submodule.smul_mem _ z (h x a l)

theorem emitted_read (hu : Before b s U) (G : Geometry k) (d : Bit) :
    readSlot C s G (true,.inl d) U ∈ emitted C A b s G d := by
  rw [readSlot_active]
  refine Submodule.smul_mem _ _ ?_
  intro x a l
  change (fun i => entry (release C s G d U) (update x s (l,i)) a) ∈ _
  simp only [release_entry,update_idem,update_self]
  exact lane_in (hu _ a) _ _ _

variable [Fintype A]

theorem emitted_X (hu : U ∈ emitted C A b s G d)
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) :
    stageX s N U ∈ emitted C B b s G d := by
  intro x a l
  have he : col C B s x a l (stageX s N U) =
      ∑ y, N (l,a) y • col C A s x y.2 y.1 U := by
    funext i
    change entry (stageX _ _ _) (update x s (l,i)) a = _
    simp only [stageX_entry,update_self,update_idem,Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hu x y.2 y.1)

variable [DecidableEq A]

theorem emitted_first (hu : U ∈ emitted C A b s G d) (p : Pair k) :
    unitEdit C (stored s) p A U ∈ emitted C A b s G d := by
  intro x a l
  change (fun i => entry (unitEdit C (stored s) p A U) (update x s (l,i)) a) ∈ _
  simp only [unit_first,update_self,update_idem]
  by_cases e : l = p.1
  · simp only [e,ite_true]
    exact hu x a p.2
  · simp only [ite_eq_right e]
    exact Submodule.zero_mem _

theorem emitted_ref (hu : U ∈ emitted C A b s G d) (p : Pair k) :
    unitEdit C ref p A U ∈ emitted C A b s G d := by
  intro x a l
  change (fun i => entry (unitEdit C ref p A U) (update x s (l,i)) a) ∈ _
  simp only [unit_ref]
  exact lane_ref (hu x a l) _

omit [NeZero k] [DecidableEq A] in
theorem fiber_overlap (s : Fin n) (U V : Batch C A) :
    overlap U V = ∑ h : ExceptAt s (Pair k), ∑ x : Fin k, ∑ a, ∑ i : Fin k,
      overlap (entry U (fill s (x,i) h) a) (entry V (fill s (x,i) h) a) := by
  rw [sheet_overlap,sum_fill s]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem emitted_trace {p : ℝ} {W : Basis k} (hp : 0 ≤ p) (hb : b.family s = query G.L p W)
    (hu : U ∈ emitted C A b s G d) (hv : V ∈ emitted C A b s G d) (q : Pair k) :
    overlap U (unitEdit C (half s) q A V) = trUnit q * overlap U V := by
  rw [fiber_overlap s,fiber_overlap s U V]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have hx := lane_trace hp hb (hu (fill s 0 h) a x) (hv (fill s 0 h) a x) q
  simp only [col,LinearMap.coe_mk,AddHom.coe_mk,update_fill,Finset.mul_sum] at hx
  have hz (v : State C) : overlap v 0 = 0 := by simp
  simpa only [unit_second,fill_self,update_fill,apply_ite (overlap _),hz,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hx

end QuantumSwitch.Accuracy.Optimal.Moderate
