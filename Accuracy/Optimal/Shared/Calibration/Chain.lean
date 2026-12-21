import Accuracy.Optimal.Shared.Calibration.Uniform

/-! # Summing the centered increments and removing the regularization -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {c : ℝ} {P Q : Cuts k n}
  {s : ℕ → Finset (Cuts k n)} {p : Orient (Pair k) n}

theorem Parts.sum {I : Type} {F : I → CMatrix (Pair k)} {R T : I → ℝ}
    (s : Finset I) (h : ∀ i ∈ s, Parts (F i) (R i) (T i)) :
    Parts (∑ i ∈ s, F i) (∑ i ∈ s, R i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Parts.op (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

variable [NeZero k]

theorem telescoped (hs : ∀ j, Grid c j (s j))
    (h : ∀ j ≤ k, Level j (s j) (s (j-1)) p)
    (R : ℕ → Cuts k n) (hr : ∀ i, R i ∈ s i)
    (hP : ∀ i, ‖P-R i‖ ≤ step i) (a d : Fin n) :
    Parts (centerAt (response (R k) a d) p)
      (4 * (unitCost n / Real.sqrt k)) (4 * unitDebt n) := by
  have hi (j) (hj : j ∈ Finset.range (k+1)) :
      Parts (centerAt (link j (R j) (R (j-1)) a d) p)
        (decay j * (unitCost n / Real.sqrt k)) (decay j * unitDebt n) :=
    (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (hr _) _ (hr _) a d
      (nearby (hP j) (hP _))).mono (cost_le _ _ _) (debt_eq _ _).le
  have he := Parts.sum _ hi
  rw [center_link R (fun j => (hs j).valid _ (hr j)),← Finset.sum_mul,← Finset.sum_mul] at he
  have hc := unitCost_pos n
  exact he.mono (mul_le_mul_of_nonneg_right (decay_sum _) (by positivity))
    (mul_le_mul_of_nonneg_right (decay_sum _) (unitDebt_pos _).le)

def direct (p : Orient (Pair k) n) (P : Cuts k n) (a : Fin n) :=
  mask P a * (p a).val * (frame p (mask P))⁻¹

theorem direct_norm (h : Robust c p) (hP : Admissible c P) (a : Fin n) :
    ‖direct p P a‖ ≤ 2 :=
  (op_contract_left ((op_contract_right (rotation_norm _) _).trans
    (projection_norm (hP.proj a))) _).trans (frame_inverse h hP)

omit [NeZero k] in
theorem direct_range (hP : Admissible c P) (a : Fin n) :
    mask P a * direct p P a = direct p P a := by
  unfold direct
  simp only [← Matrix.mul_assoc,(hP.proj a).isIdempotentElem.eq]

omit [NeZero k] in
theorem direct_exact (h : Robust c p) (hP : Admissible c P) :
    avg (fun a => (p a).valᴴ * direct p P a) = 1 := by
  have he : frame p (mask P) * (frame p (mask P))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (frame_unit h hP))
  rw [frame,avg_mul] at he
  simp only [direct,back,← Matrix.mul_assoc] at he ⊢
  exact he

theorem direct_response (h : Robust c p) (hP : Admissible c P) (a d : Fin n) :
    ‖direct p P a * (p d).valᴴ - response P a d p‖ ≤ 4*(k:ℝ)⁻¹ := by
  rw [direct,response,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (op_contract_right (adjoint_contract (rotation_norm _)) _).trans
    ((op_contract_left ((op_contract_right (rotation_norm _) _).trans
      (projection_norm (hP.proj a))) _).trans (resolvent_exact h hP))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
