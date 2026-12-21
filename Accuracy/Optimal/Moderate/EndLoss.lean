import Accuracy.Optimal.Moderate.Envelope

/-! # Exponentially small losses on the two actual boundary vectors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k : ℕ} [NeZero k] {C : Protocol k n}
  {D : Fin n → Geometry k} {s t : Fin n} {c : Pattern n}

open Ensemble

theorem trim_ledger [DecidableEq (Space C (Private k) (Fin k))]
    (D : Fin n → Geometry k) (a d b : Bit) (h : ℕ) (v : State C) :
    weight (encoded D b v - trimBand a d h (encoded D b v)) ≤
      k * (ledger C D).moment d (some false) (h+1) v := by
  classical
  let E := ledger C D
  let cost (i : E.Index) := symMass false (E.eligible d i) (h+1) (E.vector i v)
  have hi : ∑ c, cost (recordAt C D c) ≤ (ledger C D).moment d (some false) (h+1) v := by
    rw [← Finset.sum_image (recordAt_injective C D).injOn]
    change (∑ i ∈ Finset.univ.image (recordAt C D), cost i) ≤ ∑ i, cost i
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [cloud_weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [map_sub,cloud_trimBand,cloud_envelope]
  exact (wave_yLoss (Equiv.refl _) (recordAt_eligible C D c a d) h _).trans
    (envelope_sym _ _ _ _)

variable {R : Thresholds k} {p ε : ℝ} {A B : Location k n}
  {hp : 0 ≤ p} {hu : p ≤ 1}

theorem Correct.endpoint_mass (hc : Correct C hp hu A B ε) (he : ε ≤ p) (b : Bit) :
    weight (endState C p A B b) ≤ k * (2*p) := by
  rw [endState,encoded_mass]
  exact mul_le_mul_of_nonneg_left (hc.upper he _ _) (by positivity)

namespace Limits

variable (H : Limits R n p)

def rows (d : Bit) := if d = 0 then H.h else H.g

omit [NeZero k] in
theorem rows_pos (d : Bit) : 0 < H.rows d := by
  rw [rows]; split
  · exact H.hh
  · exact H.hg

omit [NeZero k] in
theorem rows_admissible (A B : Location k n) (d : Bit) :
    (H.setup A B).AdmissibleCap d (H.rows d) := by
  rcases (show d = 0 ∨ d = 1 by fin_cases d <;> decide) with rfl|rfl
  · exact H.first
  · exact H.second

theorem trim_endpoint (C : Protocol k n) (A B : Location k n) (a d b : Bit) :
    weight (endState C p A B b - trimBand a d (H.rows d) (endState C p A B b)) ≤
      k * Real.exp (-(k:ℝ)) := by
  classical
  refine (trim_ledger (layout A B) a d b (H.rows d) _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : stripped C p A B b 0 =
      outMap C (Private k) (Fin k) (Lower.Frame.Q b (branch b A B).V 0)ᴴ
        ((H.setup A B).input C b 0) := by
    rw [setup,Placing.regular_input]
    rfl
  rw [he]
  exact (H.setup A B).sym_bound (C := C) (coin k n) le_rfl
    (Q_adjoint_bound b (branch b A B).V 0) b 0 d false (H.rows_admissible A B d)

theorem screened_endpoint (C : Protocol k n) (A B : Location k n) (a b : Bit) :
    weight (endState C p A B b - screened a H.rows (endState C p A B b)) ≤
      4 * k * Real.exp (-(k:ℝ)) := by
  refine (screened_loss _ _ _).trans ?_
  linarith only [H.trim_endpoint C A B a 0 b,H.trim_endpoint C A B a 1 b]

end Limits


end QuantumSwitch.Accuracy.Optimal.Moderate
