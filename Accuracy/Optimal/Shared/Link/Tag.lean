import Accuracy.Optimal.Precision.LinkCost

/-! # Separate the tags in a compensated derivative on a fixed slice -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision Precision.World Precision.Film

variable {k K : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  [NeZero k] (x : Wave k K X) (c d : Bit) (G : Geometry k) (O : Angles k K)
  (M : Matrix (Fin k × Y) (WireOut k K × X) ℂ)

def contribution (a : Tag K) (p : Pair k) :=
  ∑ r : Pair k, energy G O c d p a r.1 r.2 • x.pulse (T a) c d r

def tagged (a : Tag K) :=
  ∑ i : Fin k, ∑ j : Fin k, act ((Matrix.single i j (1:ℂ)) ⊗ₖ (1 : CMatrix Y))
    (act M (contribution x c d G O a (i,j)))

theorem sliced_eq : x.sliced c d G O M = ∑ a, tagged x c d G O M a := by
  have he (p : Pair k) : x.links c d G O p = ∑ a, contribution x c d G O a p := by
    rw [Wave.links,Wave.corrected,add_comm,add_sub_cancel_right]
    rfl
  simp only [Wave.sliced,he,map_sum,tagged]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [NeZero k] in
theorem project_single (i j l : Fin k) (y : Y) (v : Fin k × Y → ℂ) :
    (((Matrix.single i j (1:ℂ)) ⊗ₖ (1 : CMatrix Y)) *ᵥ v) (l,y) =
      if i = l then v (j,y) else 0 := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.single_apply,Matrix.one_apply,
    ite_mul,mul_ite,ite_and,Finset.sum_ite_irrel]

theorem tagged_at (a : Tag K) (w : World k K) (i : Fin k) (y : Y) :
    tagged x c d G O M a w (i,y) =
      ∑ j, ∑ r : Pair k, energy G O c d (i,j) a r.1 r.2 *
        act M (x.pulse (T a) c d r) w (j,y) := by
  simp only [tagged,ContinuousMap.sum_apply,Finset.sum_apply,
    Film.act_at ((Matrix.single _ _ _) ⊗ₖ _),project_single,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [contribution,map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end QuantumSwitch.Accuracy.Optimal.Shared.Link
