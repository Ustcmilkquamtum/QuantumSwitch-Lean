import Accuracy.Optimal.Moderate.PanelCost

/-!
# Bounding any coefficient that occurs when a cutoff is differentiated

We use the number of letters as a coarse complexity parameter. The
estimate also holds for previously stamped coefficients, so one never
has to differentiate a cutoff twice.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable {j : ℕ}

def Charge (D : Protocol k n) (P : RecordOp k n) (j : ℕ) : Prop :=
  ∃ T : PrintOp k n (Reserve D), Realizes P T ∧
    ∀ v, weight (T v) ≤ (roughStep k n ^ j)^2 * weight v

theorem Charge.commutes (h : Charge D P j) : Commutes P := h.choose_spec.1.commute

theorem charge_one (D : Protocol k n) : Charge D 1 0 :=
  ⟨1,realizes_one,fun _ => by simp⟩

variable [NeZero k]

theorem charge_path (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool) (l m : Pair k) :
    Charge D (markPath k X Y w l m) (2*w.length+1) := by
  refine ⟨printedPath k X Y w l m,represents_path w l m,fun v => ?_⟩
  have h := (path_truncated (X := X) (Y := Y) w (freeRows_pos n)).entry l m v
  rw [free_stepCost,← pow_mul,mul_comm (2:ℕ),pow_mul] at h
  exact h

theorem Charge.add (h : Charge D P j) (d : Letter) (l r : Pair k) :
    Charge D (d.block X Y l r * P) (j+1) := by
  obtain ⟨T,hT,hc⟩ := h
  refine ⟨_,hT.letter (X := X) (Y := Y) d l r,fun v => ?_⟩
  have he := (inked_truncated (X := X) (Y := Y) d (freeRows_pos n)).entry l r (T v)
  rw [free_stepCost] at he
  rw [Module.End.mul_apply,pow_succ' (roughStep k n) j,mul_pow,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hc v) (sq_nonneg _))

theorem Charge.pair (h : Charge D P j) (hc : Correct D hp hu A B ε) (he : ε ≤ p)
    (m u : Pair k) :
    ‖P (readings D p A B m u) (emptyTape k n)‖ ≤ (2*k : ℝ) * roughStep k n ^ j := by
  obtain ⟨T,hT,hw⟩ := h
  let f := testPrint (endpoint (layout A B) 0 (stripped D p A B 0 0) u)
  let v := edge 1 (stripped D p A.raw B.raw 1 0) m
  have hr : readings D p A B m u = fun z => f (printMap (layout A B) z v) :=
    funext (readings_edge D p A B m u)
  rw [hr,hT.act]
  dsimp only [v]
  rw [print_endpoint]
  have hm (b : Bit) (i : Pair k) : weight (panel i (endState D p A B b)) ≤ (2*k : ℝ) := by
    refine (panel_le _ _).trans ((hc.endpoint_mass he b).trans ?_)
    nlinarith only [hu,Nat.cast_nonneg (α := ℝ) k]
  change ‖overlap (panel u (endState D p A B 0)) (T (panel m (endState D p A B 1)))‖ ≤ _
  have hn := (zero_le_one.trans (roughStep_one k n))
  apply le_of_sq_le_sq _ (by positivity)
  refine (overlap_sq _ _).trans ?_
  refine (mul_le_mul (hm 0 u) ((hw _).trans
    (mul_le_mul_of_nonneg_left (hm 1 m) (sq_nonneg _))) (weight_nonneg _) (by positivity)).trans_eq ?_
  ring


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
