import Accuracy.Optimal.Moderate.CenteredUnits

/-!
# Joint fresh-coordinate trace law

The span keeps the same input vector for every value of the exposed
second coordinate. Different summands may use different past vectors,
different reference states, and different captured coordinates.
-/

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

def lane (C : Protocol k n) (b : Base (Wire k) (Private k) n)
    (s : Fin n) (G : Geometry k) (d : Bit) : Submodule ℂ (Fin k → State C) :=
  Submodule.span ℂ {L | ∃ u ∈ sector C (Fin k) (b.before s.val),
    ∃ x, L = fun i => resolve C s G d (x,i) u}

theorem lane_in {u : State C} (h : u ∈ sector C (Fin k) (b.before s.val))
    (G : Geometry k) (d : Bit) (x : Fin k) :
    (fun i => resolve C s G d (x,i) u) ∈ lane C b s G d :=
  Submodule.subset_span ⟨u,h,x,rfl⟩

theorem lane_pair {L N : Fin k → State C} {p : ℝ} {W : Basis k}
    (hp : 0 ≤ p) (hb : b.family s = query G.L p W)
    (hL : L ∈ lane C b s G d) (hN : N ∈ lane C b s G d) (i j z : Fin k) :
    overlap (L i) (N j) = if i = j then overlap (L z) (N z) else 0 := by
  induction hL using Submodule.span_induction with
  | mem L hL =>
    rcases hL with ⟨u,hu,x,rfl⟩
    induction hN using Submodule.span_induction with
    | mem N hN =>
      rcases hN with ⟨v,hv,y,rfl⟩
      exact resolve_overlap hp hb hu hv d x y i j z
    | zero => simp
    | add _ _ _ _ hi hj =>
      simp only [Pi.add_apply,overlap_add_right,hi,hj]
      split <;> simp
    | smul a _ _ hi =>
      simp only [Pi.smul_apply,overlap_smul_right,hi]
      split <;> simp
  | zero => simp
  | add _ _ _ _ hi hj =>
    simp only [Pi.add_apply,overlap_add_left,hi,hj]
    split <;> simp
  | smul a _ _ hi =>
    simp only [Pi.smul_apply,overlap_smul_left,hi]
    split <;> simp

theorem lane_trace {L N : Fin k → State C} {p : ℝ} {W : Basis k}
    (hp : 0 ≤ p) (hb : b.family s = query G.L p W)
    (hL : L ∈ lane C b s G d) (hN : N ∈ lane C b s G d) (q : Pair k) :
    overlap (L q.1) (N q.2) = trUnit q * ∑ i, overlap (L i) (N i) := by
  have he (i : Fin k) : overlap (L i) (N i) = overlap (L 0) (N 0) :=
    (lane_pair hp hb hL hN i i 0).trans (ite_eq_left rfl)
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [lane_pair hp hb hL hN q.1 q.2 0,trUnit]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  split
  · rw [← mul_assoc,inv_mul_cancel₀ hk,one_mul]
  · rw [zero_mul]

omit [NeZero k] in
theorem changeRef_before (h : u ∈ sector C (Fin k) (b.before s.val)) (N : CMatrix (Fin k)) :
    changeRef C N u ∈ sector C (Fin k) (b.before s.val) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨L,hL,j,x,rfl⟩
    rw [changeRef_atom]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (atom_mem hL _ _)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha

theorem changeRef_resolve (G : Geometry k) (d : Bit) (s : Fin n) (q : Pair k)
    (N : CMatrix (Fin k)) (u : State C) :
    changeRef C N (resolve C s G d q u) = resolve C s G d q (changeRef C N u) := by
  funext ⟨a,x,z⟩
  have e (v : State C) (i : Fin k) : resolve C s G d q v (i,x,z) =
      ∑ j, collapse G d q (x s) j * v (i,update x s j,z) :=
    recordOp_apply s (collapse G d q) v i x z
  simp only [changeRef,LinearMap.coe_mk,AddHom.coe_mk,e,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem lane_ref {L : Fin k → State C} (hL : L ∈ lane C b s G d) (N : CMatrix (Fin k)) :
    (fun i => changeRef C N (L i)) ∈ lane C b s G d := by
  induction hL using Submodule.span_induction with
  | mem L hL =>
    rcases hL with ⟨u,hu,x,rfl⟩
    simp only [changeRef_resolve]
    exact lane_in (changeRef_before hu N) G d x
  | zero => simp; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj =>
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hi hj
  | smul a _ _ hi =>
    simp only [Pi.smul_apply,map_smul]
    exact Submodule.smul_mem _ a hi

end QuantumSwitch.Accuracy.Optimal.Moderate
