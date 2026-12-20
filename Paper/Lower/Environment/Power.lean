import Paper.Lower.Environment.Average
import Paper.Lower.Environment.Sequential

/-!
# Testing every selected environment against the same Haar vector
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young
open Yoshida hiding weight
open scoped Kronecker Matrix.Norms.L2Operator

variable {T X Y : Register} {R E Z : Type} [Fintype R] [DecidableEq R]
  {A : R → CMatrix T} {C : ℝ} {k n : ℕ}

def RowBound (A : R → CMatrix T) (C : ℝ) : Prop :=
  ∀ u : R → ℂ, weight u ≤ 1 → ‖∑ i, u i • A i‖ ^ 2 ≤ C / (Fintype.card R : ℝ)

def rowStep (u : R → ℂ) (_ : ℕ) (i : R) : CMatrix Unit := u i • 1

def rowTest (u : R → ℂ) (k : ℕ) :=
  sequential (fun _ : Unit => 1) (rowStep u) k

omit [Fintype R] [DecidableEq R] in
theorem row_entry (u : R → ℂ) (w : Unit) (x : Words k R) :
    rowTest u k w x = ∏ i, u (x i) := by
  induction k with
  | zero => simp [rowTest, sequential]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change appendStep (rowTest u k) (rowStep u k) w x = _
    cases w
    simp [appendStep, rowStep, ih, mul_comm]

def direction (r : R) (U : Matrix.unitaryGroup R ℂ) : R → ℂ := fun i => conj (U.val i r)

theorem direction_weight (r : R) (U : Matrix.unitaryGroup R ℂ) :
    weight (direction r U) = 1 := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hh : overlap (fun i => U.val i r) (fun i => U.val i r) = 1 := by
    simpa [Matrix.mul_apply,overlap] using congrFun (congrFun h r) r
  rw [overlap_self] at hh
  have he : weight (fun i => U.val i r) = 1 := by exact_mod_cast hh
  simpa [direction, weight] using he

theorem row_orbit (r : R) (U : Matrix.unitaryGroup R ℂ) (k : ℕ) :
    orbit (seed r k) U = (rowTest (direction r U) k)ᴴ * rowTest (direction r U) k := by
  ext a b
  simp [Matrix.mul_apply, row_entry, direction, seed_orbit, map_prod]

omit [DecidableEq R] in
theorem row_bound_step (h : RowBound A C) {u : R → ℂ} (hu : weight u ≤ 1) (m : ℕ) :
    Bound (C / (Fintype.card R : ℝ)) (∑ i, rowStep u m i ⊗ₖ A i) := by
  have hh := (Bound.of_norm _).mono (h u hu)
  have he : (∑ i, rowStep u m i ⊗ₖ A i) =
      (1 : CMatrix Unit) ⊗ₖ (∑ i, u i • A i) := by
    ext a b
    simp [rowStep, Matrix.sum_apply]
  rw [he]
  exact hh.tensor_left

variable [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] [DecidableEq Z]
  {c : Comb T X Y n} {v : Space c E Z → ℂ} {b : Base T E n}
  {ι : R ↪ E}

theorem row_test_bound (e : Fin k ↪o Fin n)
    (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hc : RowBound A C)
    (r : R) (U : Matrix.unitaryGroup R ℂ) :
    ‖evaluate c ι e v (orbit (seed r k) U)‖ ≤
      (C / (Fintype.card R : ℝ)) ^ k * weight v := by
  obtain ⟨d⟩ := ‹Nonempty E›
  have hu := (direction_weight r U).le
  have hp : 0 ≤ C / (Fintype.card R : ℝ) := (sq_nonneg _).trans (hc _ hu)
  rw [evaluate_apply, row_orbit, contract_overlap c ι e d, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]
  have hs := sequential_bound (fun _ : Unit => 1) (rowStep (direction r U)) ι d e he hv
    (by simp [weight]) (a := fun _ => C / (Fintype.card R : ℝ)) (fun _ => hp)
    (row_bound_step hc hu)
  simpa only [rowTest, Finset.prod_const, Finset.card_range] using hs

end

end QuantumSwitch.Paper.Lower.Environment
