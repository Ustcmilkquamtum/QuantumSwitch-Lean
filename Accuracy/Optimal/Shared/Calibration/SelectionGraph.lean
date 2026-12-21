import Accuracy.Optimal.Shared.Calibration

/-!
# Closedness and boundedness of the calibration witnesses

The two matrix range and reconstruction constraints are exact. Each
product-vector test defines a closed set and arbitrary intersections
preserve closedness, so the relation is closed without a countable net.
-/

open Matrix QIT MeasureTheory TopologicalSpace Filter
open scoped Topology Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower Lower.Frame

set_option maxHeartbeats 650000
variable {k n : ℕ}

abbrev Witness (k n : ℕ) := (Fin n → CMatrix (Pair k)) × (Fin n → ℂ)

abbrev Choices (k n : ℕ) (B : ℝ) := ↥(Metric.closedBall (0 : Witness k n) B)

theorem witness_mem {O : Orient (Pair k) n} {P : Cuts k n}
    {C : Fin n → CMatrix (Pair k)} {t : Fin n → ℂ} {B : ℝ}
    (h : Calibrated O P.1 P.2 C t B) (hb : 0 ≤ B) :
    (C,t) ∈ Metric.closedBall (0 : Witness k n) B := by
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg hb).mpr h.bounded,(pi_norm_le_iff_of_nonneg hb).mpr h.scalar⟩

variable {X : Type} [TopologicalSpace X]

theorem mask_continuous (P : X → Cuts k n) (hp : Continuous P) (a : Fin n) :
    Continuous (fun x => mask (P x) a) := by
  apply continuous_matrix
  intro i j
  simp only [mask,Matrix.kroneckerMap_apply]
  exact (((continuous_apply a).comp hp.fst).matrix_elem _ _).mul
    (((continuous_apply a).comp hp.snd).matrix_elem _ _)

theorem product_closed {M : X → CMatrix (Pair k)} (hm : Continuous M) (b : ℝ) :
    IsClosed {x | ProductBound (M x) b} := by
  simp only [ProductBound,Set.ofPred_forall]
  repeat' (apply isClosed_iInter; intro)
  apply isClosed_le _ continuous_const
  unfold overlap
  fun_prop

theorem calibrated_closed (O : Orient (Pair k) n) (B : ℝ)
    (P : X → Cuts k n) (Z : X → Witness k n) (hp : Continuous P) (hz : Continuous Z) :
    IsClosed {x | Calibrated O (P x).1 (P x).2 (Z x).1 (Z x).2 B} := by
  have hc (a : Fin n) : Continuous (fun x => (Z x).1 a) := (continuous_apply a).comp hz.fst
  have ht (a : Fin n) : Continuous (fun x => (Z x).2 a) := (continuous_apply a).comp hz.snd
  have err (a d : Fin n) : Continuous (fun x =>
      orientationError O (P x).1 (P x).2 (Z x).1 (Z x).2 a d) := by
    apply Continuous.sub ((hc a).mul continuous_const)
    exact ((ht a).smul (mask_continuous P hp a)).if_const _ continuous_const
  have he (x : X) : Calibrated O (P x).1 (P x).2 (Z x).1 (Z x).2 B ↔
      (∀ a, mask (P x) a * (Z x).1 a = (Z x).1 a) ∧
      (∑ a, (O a).valᴴ * (Z x).1 a = (n:ℂ) • (1 : CMatrix (Pair k))) ∧
      (∀ a, ‖(Z x).1 a‖ ≤ B) ∧ (∀ a, ‖(Z x).2 a‖ ≤ B) ∧
      ∀ a d, ProductBound (orientationError O (P x).1 (P x).2 (Z x).1 (Z x).2 a d)
        (B / Real.sqrt k) :=
    ⟨fun h => ⟨h.range,h.exact_sum,h.bounded,h.scalar,h.product⟩,
     fun ⟨h₁,h₂,h₃,h₄,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩⟩
  simp only [he,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_eq ((mask_continuous P hp a).mul (hc a)) (hc a)
  · exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_const.mul (hc a))
      continuous_const
  · exact isClosed_iInter fun a => isClosed_le (hc a).norm continuous_const
  · exact isClosed_iInter fun a => isClosed_le (ht a).norm continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun d => product_closed (err a d) _

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
