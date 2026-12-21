import Accuracy.Optimal.Moderate.RealizeMarks

/-! # Action of a printed block matrix on the two external wires -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

abbrev Dense (k n : ℕ) (G : Type) := (Pair k × Words n (Ink k) × G) → ℂ

def panel (i : Pair k) : Dense k n G →ₗ[ℂ] Print k n G where
  toFun v z := v (i,z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem panel_ext {u v : Dense k n G} (h : ∀ i, panel i u = panel i v) : u = v := by
  funext ⟨i,z⟩
  exact congrFun (h i) z

theorem panel_overlap [Fintype G] (u v : Dense k n G) :
    overlap u v = ∑ i, overlap (panel i u) (panel i v) :=
  Fintype.sum_prod_type _

theorem panel_weight [Fintype G] (v : Dense k n G) :
    weight v = ∑ i, weight (panel i v) :=
  Fintype.sum_prod_type _

def push (M : PrintBlock k n G) : Module.End ℂ (Dense k n G) where
  toFun v z := (∑ j, M z.1 j (panel j v)) z.2
  map_add' _ _ := by funext z; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext z; simp [Finset.mul_sum]

theorem panel_push (M : PrintBlock k n G) (v : Dense k n G) (i : Pair k) :
    panel i (push M v) = ∑ j, M i j (panel j v) := rfl

theorem push_mul (M N : PrintBlock k n G) (v : Dense k n G) :
    push (M * N) v = push M (push N v) := by
  apply panel_ext
  intro i
  simp only [panel_push,Matrix.mul_apply,LinearMap.sum_apply,Module.End.mul_apply,map_sum]
  rw [Finset.sum_comm]

def spread (M : CMatrix (Pair k)) : Module.End ℂ (Dense k n G) where
  toFun v z := (∑ j, M z.1 j • panel j v) z.2
  map_add' _ _ := by funext z; simp [Finset.sum_add_distrib,smul_add]
  map_smul' _ _ := by funext z; simp [Finset.mul_sum,mul_left_comm]

theorem panel_spread (M : CMatrix (Pair k)) (v : Dense k n G) (i : Pair k) :
    panel i (spread M v) = ∑ j, M i j • panel j v := rfl

theorem spread_one (v : Dense k n G) : spread 1 v = v := by
  apply panel_ext
  intro i
  rw [panel_spread]
  simp [Matrix.one_apply,ite_smul]

theorem sandwich [Fintype G] (M N : PrintBlock k n G) (U : CMatrix (Pair k))
    (u v : Dense k n G) :
    overlap u (push M (spread U (push N v))) =
      ∑ j, ∑ l, ∑ i, ∑ r, U r l * overlap (panel i u) (M i r (N l j (panel j v))) := by
  rw [panel_overlap]
  simp only [panel_push,panel_spread,map_sum,map_smul,overlap_sum_right,
    overlap_smul_right,Finset.mul_sum]
  let f (i r l j : Pair k) := U r l * overlap (panel i u) (M i r (N l j (panel j v)))
  change (∑ i, ∑ r, ∑ l, ∑ j, f i r l j) = ∑ j, ∑ l, ∑ i, ∑ r, f i r l j
  have aux (g : Pair k → Pair k → Pair k → ℂ) :
      (∑ i, ∑ j, ∑ r, g i j r) = ∑ r, ∑ i, ∑ j, g i j r := by
    conv => lhs; arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  conv => lhs; arg 2; ext; rw [aux]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => aux _


end QuantumSwitch.Accuracy.Optimal.Moderate
