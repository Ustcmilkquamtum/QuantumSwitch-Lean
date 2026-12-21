import Accuracy.Optimal.Moments.Bundle

/-! # Contracting the target column before choosing the source -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def directions (c : Bit) (hw : weight w = 1) (hv : weight v = 1) : Axes k where
  dir b := if b = c then w else v
  unit b := by split <;> assumption

omit [NeZero k] in
theorem Axes.marked (u : Axes k) (c e : Bit) (i j : Fin k) :
    u.unitOp (c,i) (e,j) = ∑ x, u.dir c x • mark c e x (u.dir e) i j := by
  ext s t
  rw [unitOp_entry]
  rcases s with _|⟨a,p,d⟩
  · simp [mark,Matrix.sum_apply]
  rcases t with _|⟨b,r,f⟩
  · simp [mark,Matrix.sum_apply]
  simp only [mark,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,Option.some.injEq,
    Prod.mk.injEq,ite_and,smul_eq_mul,mul_ite,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,some_apply,
    apply_ite (starRingEnd ℂ),ite_mul,mul_one,zero_mul,mul_zero,map_zero]
  split_ifs <;> first | rfl | grind

omit [NeZero k] in
theorem Axes.random_eq (u : Axes k) (q : ℕ) (c e : Bit) (x : Sample k) :
    Column.random (symbol q c e (u.dir e) (outcome c e false x)) (u.dir c) =
      (u.rep q).lamp c e (collectiveK x) := by
  have ht (i j : Fin k) :
      (u.rep q).unit (c,i) (e,j) =
        ∑ z, u.dir c z • collectiveOp q (mark c e z (u.dir e) i j) := by
    change collectiveOp q (u.unitOp (c,i) (e,j)) = _
    simp only [marked,TapeLayout.collective_scale,TapeLayout.collective_sum]
  simp only [Column.random,symbol,WordAct.lamp,ht,Finset.smul_sum,outcome_entry,turn,
    Bool.false_eq_true,ite_false]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => smul_comm _ _ _

omit [NeZero k] in
theorem random_bundle (hw : weight w = 1) (hv : weight v = 1) (hne : c ≠ e)
    (L : Layers) (q : ℕ) (X : Register) (x : Sample k) :
    Column.random (bundle q X (L.Space (Data k)) c e v (outcome c e false x)) w =
      liftOp X (shot (directions c hw hv) L q c e x) := by
  rw [shot,lamp_on_tape,← Axes.random_eq]
  change _ = stow X (L.Space (Data k)) _
  simp only [Column.random,bundle,stow_sum,stow_scale,directions,ite_true,ite_eq_right hne.symm]

end QuantumSwitch.Accuracy.Optimal.Moments
