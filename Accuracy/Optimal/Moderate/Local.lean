import Accuracy.Optimal.Moderate.Aggregate

/-!
# Local private updates and disjoint Bell tests
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

def setPair (s : Fin n) (x : Site n → Fin k) (a : Pair k) :=
  update (update x (stored s) a.1) (half s) a.2

theorem at_setPair (s : Fin n) (x : Site n → Fin k) (a : Pair k) :
    atPair (setPair s x a) = update (atPair x) s a := by
  funext j
  by_cases hj : j = s <;> simp [atPair,setPair,stored,half,hj]

theorem setPair_ref (s : Fin n) (x : Site n → Fin k) (a : Pair k) :
    setPair s x a ref = x ref := by simp [setPair,stored,half,ref]

theorem setPair_target (s : Fin n) (x : Site n → Fin k) (a : Pair k) :
    setPair s x a target = x target := by simp [setPair,stored,half,target]

def LocalAt (s : Fin n) (L : Wave n (Fin k) G →ₗ[ℂ] Wave n (Fin k) H) : Prop :=
  ∀ j : Site n, j ≠ stored s → j ≠ half s → ∀ a b v, L (cell j a b v) = cell j a b (L v)

variable {L : Wave n (Fin k) G →ₗ[ℂ] Wave n (Fin k) H}

theorem LocalAt.link (hl : LocalAt s L) {a b : Site n}
    (ha : a ≠ stored s) (ha' : a ≠ half s) (hb : b ≠ stored s) (hb' : b ≠ half s)
    (v : Wave n (Fin k) G) :
    L (Paper.Lower.Reverse.link a b v) = Paper.Lower.Reverse.link a b (L v) := by
  simp only [link_eq,map_smul,map_sum,hl a ha ha',hl b hb hb']

theorem LocalAt.triple (hl : LocalAt s L) (ht : t ≠ s) (hi : i ≠ s)
    (v : Wave n (Fin k) G) :
    L (Moderate.triple t i v) = Moderate.triple t i (L v) := by
  unfold Moderate.triple top middle lastTest
  rw [hl.link,hl.link,hl.link] <;> simp [ref,target,stored,half,ht,hi]

variable [Fintype R]

def localOp (s : Fin n) (amp : Pair k → H → R → ℂ)
    (src : Pair k → H → R → Pair k × G) :
    Wave n (Fin k) G →ₗ[ℂ] Wave n (Fin k) H where
  toFun u p := ∑ j, amp (atPair p.1 s) p.2 j *
    u (setPair s p.1 (src (atPair p.1 s) p.2 j).1,(src (atPair p.1 s) p.2 j).2)
  map_add' u v := by funext p; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by funext p; simp [Finset.mul_sum,mul_left_comm]

theorem localOp_cell (s : Fin n) (amp : Pair k → H → R → ℂ)
    (src : Pair k → H → R → Pair k × G) :
    LocalAt s (localOp s amp src) := by
  intro j ha hb a b v
  funext ⟨x,g⟩
  have he : atPair (update x j b) s = atPair x s := by
    simp [atPair,ha.symm,hb.symm]
  have hf (p : Pair k) : setPair s (update x j b) p = update (setPair s x p) j b := by
    rw [setPair,update_comm ha,update_comm hb]
    rfl
  have hg (p : Pair k) : setPair s x p j = x j := by simp [setPair,ha,hb]
  by_cases h : x j = a <;> simp [localOp,cell_apply,he,hf,hg,h]


end QuantumSwitch.Accuracy.Optimal.Moderate
