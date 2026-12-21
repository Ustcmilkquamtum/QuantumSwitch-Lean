import Accuracy.Optimal.Precision.Coherence

/-!
# Response at the reference tag

The good AB branch in the ideal server has precisely one private A
metric. Its cross entries are the physical matrix Z divided by 2k².
Testing an arbitrary endpoint matrix costs a single factor of its
operator norm, independent of the number of its entries.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

variable [NeZero k] [NeZero K] {n : ℕ} {ε : ℝ} {C : Circuit k K n}

omit [NeZero k] in
theorem private_cross (G : Geometry k) (O : Angles k K) (hO : O 0 = 1) (p q : Pair k) :
    (∑ e : Env k K, conj (privateA G O (0,0) 0 p.1 p.2 e) *
      privateA G O (0,0) 1 q.1 q.2 e) = metric G p q := by
  rw [Fintype.sum_prod_type]
  simp only [privateA,angle_ref,hO,rotated_one,mul_ite,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  exact (left_pair _ _).trans (G.rec_cross _ _ _ _)

omit [NeZero k] in
theorem success_cross (G : Geometry k) (O : Angles k K) (hO : O 0 = 1) (p q : Pair k) :
    (∑ e : Joint k K, conj (success G O (0,0) 0 e p) * success G O (0,0) 1 e q) =
      (2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2 * metric G p q := by
  rw [Fintype.sum_prod_type, ← private_cross G O hO, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [success,starB,apply_ite (starRingEnd ℂ),mul_ite,ite_mul]
  have h : (bell k)^2 = (k : ℂ)⁻¹ := by rw [sq,bell_sq]
  rw [h]
  rw [show (2 : ℂ)⁻¹ = bell 2 * bell 2 from by simpa using (bell_sq 2).symm]
  ring

def contract (P Q : CMatrix (Pair k)) : ℂ := ∑ p, ∑ q, P p q * Q p q

def observed {E : Type} [Fintype E] (A : E → CMatrix (WireOut k K))
    (F : Frames k K) : CMatrix (Pair k) :=
  Matrix.of fun p q => ∑ e, conj (((upper (0,0) F 0)ᴴ *ᵥ
    runVec A (initial k (0,0) 0 0) e) p) *
    (((upper (0,0) F 1)ᴴ *ᵥ runVec A (initial k (0,0) 0 1) e) q)

theorem observed_ideal (G : Geometry k) (O : Angles k K) (hO : O 0 = 1)
    (F : Frames k K) :
    observed (ideal G O F) F = ((2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2) • metric G := by
  ext p q
  simp only [observed, Matrix.of_apply, ideal_upper, success_cross G O hO, Matrix.smul_apply,
    smul_eq_mul]

omit [NeZero k] in
theorem observed_contract {E : Type} [Fintype E] (A : E → CMatrix (WireOut k K))
    (F : Frames k K) (P : CMatrix (Pair k)) :
    contract P (observed A F) = test A (initial k (0,0) 0 0) (initial k (0,0) 0 1)
      (((upper (0,0) F 0)ᴴ)ᴴ * P * (upper (0,0) F 1)ᴴ) := by
  rw [test_compress]
  have he (v : Pair k → ℂ) (r : Pair k) : (P *ᵥ v) r = ∑ q, P r q * v q := rfl
  simp only [contract, observed, Matrix.of_apply, overlap, he, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Simulates.observed_error (h : Simulates C ε)
    (G : Geometry k) (O : Angles k K) (hO : O 0 = 1) (F : Frames k K)
    {P : CMatrix (Pair k)} {B : ℝ} (hb : 0 < B) (hp : Bound (B^2) P) :
    ‖contract P (observed (source C G O F) F) -
      contract P (((2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2) • metric G)‖ ≤ B * (4*ε) := by
  obtain ⟨Φ,hΦ,hq⟩ := h.apply G O F
  rw [← observed_ideal G O hO F, observed_contract, observed_contract]
  apply test_scaled hq hΦ (ideal_map G O F) (initial_weight _ _ _) (initial_weight _ _ _)
    (initial_disjoint (by simp)) hb
  have hu := (iso_bound (upper_iso ((0,0) : Tag K) F 0)).adjoint (by norm_num)
  have hv := (iso_bound (upper_iso ((0,0) : Tag K) F 1)).adjoint (by norm_num)
  have hw := hp.comp (hu.adjoint (by norm_num)) (by norm_num)
  simpa using hv.comp hw (by positivity)

end QuantumSwitch.Accuracy.Optimal.Precision
