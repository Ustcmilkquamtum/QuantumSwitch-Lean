import Accuracy.Optimal.Moments.Axes
import Accuracy.Optimal.Ranges
import Mathlib.Analysis.Matrix.Order

/-!
# A local certificate on the live memory

At a given choice of directions the same positive potential applies to
both groups. The record matrix in the first inequality is diagonal in
the groups. Mixed matrix units are handled by a separate equality.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate MatrixOrder ComplexOrder Kronecker

namespace Chain

variable {k q : ℕ} (P : Chain k q)

def back (s : Fin q) (V : Basis k) (R : CMatrix (Release k))
    (B : CMatrix (P.X s.succ)) : CMatrix (P.X s.castSucc) :=
  (P.step s V)ᴴ * (R ⊗ₖ B) * P.step s V

/-- For a fixed axis and tilt. A scalar normalization at all cuts
permits the convention that the potential dominates the identity. -/
structure Potential (u : Axes k) (V : Basis k) (η R : ℝ) where
  value : ∀ t, CMatrix (P.X t)
  lower : ∀ t, 1 ≤ value t
  start : (overlap P.start (value 0 *ᵥ P.start)).re ≤ Real.exp (R*η)
  step : ∀ s : Fin q, P.back s V (1 + η • u.select) (value s.succ) ≤ value s.castSucc
  cross : ∀ (s : Fin q) (i j : Data k), i.1 ≠ j.1 →
    P.back s V (u.unitOp i j) (value s.succ) = 0

def Controlled (A : ℝ) : Prop :=
  ∀ (u : Axes k) (V : Basis k) (η : ℝ), 0 < η → η ≤ 1/A →
    Nonempty (P.Potential u V η (A*k*load q k))

variable {P} {V : Basis k} {s : Fin q} {R B : CMatrix (Release k)}

theorem back_add (T : CMatrix (P.X s.succ)) :
    P.back s V (R+B) T = P.back s V R T + P.back s V B T := by
  rw [back,back,back,add_kronecker, Matrix.mul_add,Matrix.add_mul]

theorem back_smul (T : CMatrix (P.X s.succ)) (z : ℂ) :
    P.back s V (z • R) T = z • P.back s V R T := by
  rw [back,back,smul_kronecker, Matrix.mul_smul,Matrix.smul_mul]

theorem back_sum {I : Type} (T : CMatrix (P.X s.succ)) (A : I → CMatrix (Release k))
    (d : Finset I) :
    P.back s V (∑ i ∈ d, A i) T = ∑ i ∈ d, P.back s V (A i) T := by
  classical
  induction d using Finset.induction_on with
  | empty => simp [back]
  | @insert i d hi h =>
    rw [Finset.sum_insert hi,back_add,h,Finset.sum_insert hi]

end Chain

namespace Axes

variable {k : ℕ} (u : Axes k)

theorem place_add (A B : CMatrix (Data k)) :
    u.place (A+B) = u.place A + u.place B := by
  rw [place,place,place,Matrix.mul_add,Matrix.add_mul]

theorem place_smul (A : CMatrix (Data k)) (z : ℝ) :
    u.place (z • A) = z • u.place A := by
  rw [place,place,Matrix.mul_smul,Matrix.smul_mul]

theorem place_units (A : CMatrix (Data k)) :
    u.place A = ∑ i, ∑ j, A i j • u.unitOp i j := by
  ext r s
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unitOp_entry,
    place,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [starRingEnd_apply]; ring

theorem represent_add (A B : CMatrix (Data k)) :
    u.represent (A+B) = u.represent A + u.place B := by
  rw [represent,represent,place_add,add_assoc]

theorem represent_tilt (η : ℝ) :
    u.represent (1 + η • (1 : CMatrix (Data k))) = 1 + η • u.select := by
  rw [represent_add,represent_one,place_smul,place_one]

end Axes

namespace Chain.Potential

variable {k q : ℕ} {P : Chain k q} {u : Axes k} {V : Basis k} {η R : ℝ}
  (H : P.Potential u V η R)

theorem offdiag (s : Fin q) {A : CMatrix (Data k)}
    (ha : ∀ i j : Data k, i.1 = j.1 → A i j = 0) :
    P.back s V (u.place A) (H.value s.succ) = 0 := by
  rw [u.place_units,back_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [back_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [back_smul]
  by_cases h : i.1 = j.1
  · rw [ha i j h,zero_smul]
  · rw [H.cross s i j h,smul_zero]

theorem mixed (s : Fin q) {A : CMatrix (Data k)}
    (ha : ∀ i j : Data k, i.1 = j.1 → A i j = 0) :
    P.back s V (u.represent (1 + η • (1 : CMatrix (Data k)) + A)) (H.value s.succ)
      ≤ H.value s.castSucc := by
  rw [u.represent_add,u.represent_tilt,back_add,H.offdiag s ha,add_zero]
  exact H.step s

end Chain.Potential
end QuantumSwitch.Accuracy.Optimal.Moments
