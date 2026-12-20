import Accuracy.Cut.Exposure

/-!
# Purifying the external circuit in the erasure experiment

A finite comb retains all workspace coherently until its final
discard. The last family of Kraus operators is stacked into columns
of one final isometry. In particular, no extra dephasing of the
workspace or of classical histories is used for the score hypothesis.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

variable {T X Y Z K : Register} {n : ℕ}

def stack (D : K → Matrix Y X ℂ) : Matrix (Y × K) X ℂ := Matrix.of fun p x => D p.2 p.1 x

theorem stack_iso (D : K → Matrix Y X ℂ) (h : ∑ k, (D k)ᴴ * D k = 1) :
    (stack D)ᴴ * stack D = 1 := by
  rw [← h]
  ext
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,stack,
    Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem stack_map (D : K → Matrix Y X ℂ) (ρ : CMatrix X) :
    partialTraceB (stack D * ρ * (stack D)ᴴ) = MatrixMap.ofKraus D ρ := by
  ext
  simp [partialTraceB,stack,Matrix.mul_apply,MatrixMap.ofKraus,Matrix.sum_apply]

def purification {X Y : Register} {n : ℕ} (c : Comb T X Y n) : Prefix T X (Y.tensor c.env) :=
  match c with
  | .finish _ D _ => .pre (stack D) .done
  | .step _ U _ d => .pre U (.call (purification d))

theorem purification_length (c : Comb T X Y n) : (purification c).len = n := by
  induction c with
  | finish => rfl
  | step _ _ _ _ ih => exact congrArg Nat.succ ih

theorem purification_run (c : Comb T X Y n) (A : MatrixMap T T) (ρ : CMatrix X) :
    partialTraceB ((purification c).run A ρ) = c.run (fun _ => A) ρ := by
  induction c with
  | finish K D _ =>
    rw [purification,Prefix.run,LinearMap.comp_apply,Comb.lift_apply,Comb.run]
    exact stack_map D ρ
  | step R U hU d ih =>
    rw [purification,Prefix.run,Prefix.run,LinearMap.comp_apply,LinearMap.comp_apply,
      Comb.lift_apply,ih,Comb.run_step_apply]

theorem purification_trace (c : Comb T X Y n) (A : Channel T T) (ρ : CMatrix X) :
    ((purification c).run A.map ρ).trace = ρ.trace := by
  have he (M : CMatrix (Y × c.env)) : (partialTraceB M).trace = M.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,partialTraceB,Fintype.sum_prod_type]
  rw [← he,purification_run]
  exact c.run_tp _ (fun _ => A.tracePreserving) ρ

theorem purification_count (c : Comb T X Y n) (A : Channel T T) (E : MatrixMap T T)
    {b : ℝ} (he : Rare (T := T) E b) (ρ : CMatrix X) (hρ : ρ.PosSemidef) :
    ((purification c).mark A.map E ρ).trace.re ≤ (n : ℝ) * b * ρ.trace.re := by
  induction c with
  | finish K D _ => simp [purification,Prefix.mark]
  | step R U hU d ih =>
    have hw := hρ.mul_mul_conjTranspose_same U
    have ht : (U * ρ * Uᴴ).trace = ρ.trace := by
      rw [Matrix.trace_mul_cycle,hU,Matrix.one_mul]
    have hp := (A.prod (Channel.idChannel R)).mapsPositive _ hw
    have hi := ih _ hp
    rw [(A.prod (Channel.idChannel R)).tracePreserving,ht] at hi
    have hh := he R _ hw
    rw [ht] at hh
    rw [purification,Prefix.mark_pre,Prefix.mark_call,Matrix.trace_add,Complex.add_re,
      purification_trace,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul]
    exact add_le_add hi hh

end QuantumSwitch.Accuracy.Erasure
