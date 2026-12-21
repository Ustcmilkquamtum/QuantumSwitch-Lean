import Accuracy.Optimal.Precision.Program.Ordinary
import Accuracy.Optimal.Precision.Program.Clipped
import Accuracy.Optimal.Precision.Program.World

/-! # Summing the orthogonal last A marks -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

theorem source_int :
    Integrable (fun x => sourceCost S C a (frames x) p s e) (World.law k K) :=
  (source_cont S C a p s e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem marked_int :
    Integrable (fun x => markedCost S C a (frames x) p s c e) (World.law k K) :=
  (marked_cont S C a p s c e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem source_sum {H : ℝ} (h : S.OrdinaryBell C a H) :
    ∑ s, (∫ x, sourceCost S C a (frames x) p s e ∂World.law k K) ≤ H * load q k := by
  rw [← integral_finsetSum _ fun s _ => source_int S C a p s e]
  refine le_trans (integral_mono (integrable_finsetSum _ fun s _ => source_int S C a p s e)
    (integrable_const (H*load q k)) ?_) (by simp)
  intro x
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos k : (0 : ℝ) < k)
  rw [Finset.mul_sum,show (k:ℝ)*(H*load q k) = H*k*load q k by ring]
  exact (Finset.sum_le_sum fun s _ => ref_cost S C a (frames x) p s e).trans (h _ _)

theorem marked_sum {H : ℝ} (h : S.OrdinaryBell C a H) (hne : c ≠ e) :
    ∑ s, (∫ x, markedCost S C a (frames x) p s c e ∂World.law k K) ≤
      priceRow R * (H*load q k + q * Real.exp (-(R:ℝ))) := by
  refine le_trans (Finset.sum_le_sum fun s _ => marked_mean S C a p s c e hne) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (source_sum S C a p e h) le_rfl)
    (sq_nonneg _)

theorem last_sum (hne : c ≠ e) :
    weight (∑ s, S.firstClipped C a F c e (S.state C a F p) s) =
      (k:ℝ)⁻¹^2 * (‖fee K S.B‖^2 * ∑ s, markedCost S C a F p s c e) := by
  rw [Filtration.Last.sum_weight _ atA atA_inj (fun s _ =>
    S.firstClipped_last C a F c e s _ hne (S.state_initial C a F p))]
  simp only [first_weight,Finset.mul_sum,markedCost]

theorem total {H : ℝ} (h : S.OrdinaryBell C a H) (hne : c ≠ e) :
    (∫ x, weight (∑ s, S.firstClipped C a (frames x) c e
      (S.state C a (frames x) p) s) ∂World.law k K) ≤
      (k:ℝ)⁻¹^2 * (‖fee K S.B‖^2 *
        (priceRow R * (H*load q k + q * Real.exp (-(R:ℝ))))) := by
  simp_rw [fun F => last_sum S C a F p c e hne]
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum _ fun s _ => marked_int S C a p s c e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (marked_sum S C a p c e h hne) (sq_nonneg _)) (sq_nonneg _)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
