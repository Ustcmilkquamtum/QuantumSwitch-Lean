import Accuracy.Optimal.Moments.Holomorphic
import Accuracy.Lower.Frame.MatrixBounds

/-! # Propagating a simultaneous change of the hidden matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Chain.Split

open QIT Matrix Lower Lower.Frame
open scoped Kronecker

variable {k q : ℕ} {P : Chain k q} (D : P.Split)

theorem last (g : CMatrix (Data k)) (s : Fin q) (x : Tape k s.val)
    (r : Release k) (b : P.X s.succ) :
    D.value g s.succ (P.peelAt s (x,r,b)) =
      ((D.slot s).plug g).mulVec (fun a => D.value g s.castSucc (x,a)) (r,b) := by
  rw [value_succ]
  simp [peelAt,peel,Matrix.mulVec,dotProduct]

theorem value_bound (hw : weight P.start ≤ 1) {g : CMatrix (Data k)} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ s, Bound (1+b) ((D.slot s).plug g)) (t : Fin (q+1)) :
    weight (D.value g t) ≤ (1+b)^t.val := by
  induction t using Fin.induction with
  | zero =>
    have he : D.value g 0 = P.state 1 0 := rfl
    rw [he,D.weight_eq]
    simpa using hw
  | succ s ih =>
    have he : (fun i => D.value g s.succ (P.peelAt s i)) =
        ((1 : CMatrix (Tape k s.val)) ⊗ₖ (D.slot s).plug g) *ᵥ D.value g s.castSucc := by
      funext ⟨x,r,y⟩
      rw [D.last]
      simp [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Matrix.one_apply,
        Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]
    rw [← weight_reindex (P.peelAt s),he,Fin.val_succ,pow_succ']
    exact ((hg s).tensor_left _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem value_exp (hw : weight P.start ≤ 1) {g : CMatrix (Data k)} {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ s, Bound (1+b) ((D.slot s).plug g)) (t : Fin (q+1)) :
    weight (D.value g t) ≤ Real.exp (b*q) := by
  refine (D.value_bound hw hb hg t).trans ?_
  have he : 1+b ≤ Real.exp b := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,mul_comm]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp t.isLt) hb

end QuantumSwitch.Accuracy.Optimal.Moments.Chain.Split
