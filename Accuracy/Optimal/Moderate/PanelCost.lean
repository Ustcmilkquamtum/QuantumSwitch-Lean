import Accuracy.Optimal.Moderate.Hit

/-! # A coarse bound on a prescribed block entry without any first-row cuts -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

variable {v : Dense k n G} {y : ℝ}

def singlePanel (j : Pair k) (w : Print k n G) : Dense k n G :=
  fun z => if z.1 = j then w z.2 else 0

theorem panel_single (i j : Pair k) (w : Print k n G) :
    panel i (singlePanel j w) = if i = j then w else 0 := by
  funext z
  by_cases h : i = j <;> simp [panel,singlePanel,h]

theorem panel_of_push (M : PrintBlock k n G) (i j : Pair k) (w : Print k n G) :
    panel i (push M (singlePanel j w)) = M i j w := by
  rw [panel_push]
  simp [panel_single,apply_ite]

variable [Fintype G]

theorem panel_le (i : Pair k) (v : Dense k n G) : weight (panel i v) ≤ weight v := by
  rw [panel_weight v]
  exact Finset.single_le_sum (f := fun j => weight (panel j v)) (fun _ _ => weight_nonneg _)
    (Finset.mem_univ i)

theorem singlePanel_weight (j : Pair k) (w : Print k n G) :
    weight (singlePanel j w) = weight w := by
  rw [panel_weight]
  simp [panel_single,apply_ite weight,show weight (0 : Print k n G) = 0 by simp [weight]]

theorem Truncated.free {F : Module.End ℂ (Dense k n G)} (h : Truncated (freeRows n) F y)
    (v : Dense k n G) : weight (F v) ≤ y * weight v := by
  have he := h.bound (stable_free 1 (F v)) (stable_free 0 v)
  rw [overlap_self,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),sq] at he
  rcases (weight_nonneg (F v)).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (mul_nonneg h.nonneg (weight_nonneg _))
  exact le_of_mul_le_mul_left he hp

theorem Truncated.entry {M : PrintBlock k n G} (h : Truncated (freeRows n) (push M) y)
    (i j : Pair k) (w : Print k n G) : weight (M i j w) ≤ y * weight w := by
  have hh := (panel_le i _).trans (h.free (singlePanel j w))
  rw [singlePanel_weight,panel_of_push] at hh
  exact hh

def roughStep (k n : ℕ) : ℝ := 8 * (k+n+1:ℝ)

theorem roughStep_one (k n : ℕ) : 1 ≤ roughStep k n := by
  unfold roughStep
  linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) n]

theorem free_stepCost (k n : ℕ) [NeZero k] :
    stepCost k (freeRows n) = (roughStep k n)^2 := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [stepCost,freeRows,rowRate,Nat.cast_add,Nat.cast_one,roughStep]
  field_simp
  ring


end QuantumSwitch.Accuracy.Optimal.Moderate
