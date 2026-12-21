import Accuracy.Optimal.Moments.Amplitude
import Accuracy.Optimal.Moments.RecordCore

/-!
# The directed record column estimate

The common measurement is allowed to select a new unit direction for
each memory outcome. Both transfer orientations have the same constant.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Lower Lower.Frame

namespace Chain

variable {k q : ℕ} [NeZero k] {P : Chain k q} {A : ℝ}

theorem Controlled.record (h : P.Controlled A) (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (hw : weight P.start ≤ 1) (D : P.Split) (K : P.Choice) (V : Basis k)
    {c e : Bit} (hne : c ≠ e) (x : Fin k) :
    ∑ z, weight (K.amp z c e x V (K.dir z)) ≤
      4 * (threshold+426) * ((A*load q k)*k^2) := by
  classical
  let T := A*load q k
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le ha hl
  have ht' : 0 < T := by linarith
  have hth := threshold_pos
  let p := fun z => (threshold+406)*(T*k^2)*weight (K.measure z (P.run V))
  let r := fun z (u : Fin k → ℂ) => if hu : weight u = 1 then
    (fixedTarget c x u hu).excess T c e (K.measure z (P.run V)) else 0
  have hp (z) : 0 ≤ p z := by
    exact mul_nonneg (by positivity) (weight_nonneg _)
  have hr (z u) (hu : weight u = 1) : 0 ≤ r z u := by
    simp only [r,dite_eq_left hu]
    exact Axes.excess_nonneg _ ht' _ _ _
  have hb (z u) (hu : weight u = 1) : weight (K.amp z c e x V u) ≤ p z + r z u := by
    simp only [r,dite_eq_left hu,K.amp_weight c e x u z V hu hne]
    exact Axes.mass_excess _ ht _ hne
  have he (u) (hu : weight u = 1) :
      ∑ z, r z u ≤ 20*(T*k^2) / 9^(2*k) := by
    simp only [r,dite_eq_left hu]
    exact h.excess ha hl K _ V hne
  refine (steering (fun z => K.amp z c e x V) (fun z => K.amp_anti c e x z V)
    K.dir K.unit p hp r hr hb (δ := 20*(T*k^2)/9^(2*k)) (by positivity) he).trans ?_
  have hw' : ∑ z, weight (K.measure z (P.run V)) ≤ 1 :=
    (K.measure_weight _).trans ((D.run_weight _).le.trans hw)
  have hsum : (∑ z, p z) ≤ (threshold+406)*(T*k^2) := by
    unfold p
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) hw'
  rw [mul_div_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hsum _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by unfold T; ring)

end Chain

theorem record_estimate : RecordEstimate := by
  intro A ha
  have hp := threshold_pos
  have ha' : 0 < A := by linarith
  refine ⟨4*(threshold+426)*A,by positivity,1,?_⟩
  intro k q hk _ hl P hw h D K c e hne V
  have ht := Finset.sum_le_sum (s := Finset.univ) fun x _ => h.record ha hl hw D K V hne x
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hcost : K.blockCost c e V = ∑ z, ∑ x, weight (K.amp z c e x V (K.dir z)) := by
    unfold Chain.Choice.blockCost
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [weight_prod,Fintype.sum_prod_type]
    rfl
  rw [hcost]
  exact ht.trans_eq (by ring)

end QuantumSwitch.Accuracy.Optimal.Moments
