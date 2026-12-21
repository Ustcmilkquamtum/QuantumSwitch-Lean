import Accuracy.Optimal.Precision.ExpectedBill
import Accuracy.Optimal.Precision.SignedRows
import Accuracy.Optimal.Precision.BellReadout

/-! # Directional test bills after extending to the common end time -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) (I T : Finset (Fin q)) (w : World k K) {D : ℝ}

theorem uRow_point :
    S.uRow C a p I c e l w =
      S.uFree C a c e l I (S.state C a (frames w) p) := by
  simp only [uRow,ContinuousMap.sum_apply,Film.act_at]
  rfl

theorem wRow_point :
    S.wRow C a p I c e l m w =
      S.wFree C a (frames w) c e l m I Finset.univ (S.state C a (frames w) p) := by
  simp only [wRow,ContinuousMap.sum_apply,Film.act_at,pulseB]
  rfl

theorem aRow_point :
    S.aRow C a p I c e l m w =
      S.aFree C a c e l m I (S.state C a (frames w) p) := by
  simp only [aRow,ContinuousMap.sum_apply,latent_apply]
  rfl

theorem common_u (h : S.HasSignedRows C a D) (hc : c ≠ e) :
    CostsAtMost (fun w => ∑ t ∈ T, S.atX C a t
      (fun l => S.uFree C a c e l I (S.state C a (frames w) p)))
      (((k:ℝ)^2+T.card) * (D*(k+load q k))) := by
  have he := (CostsAtMost.pair T (S.Bline C a 0) (S.uRow C a p I c e)).mono
    (h p I c e hc T).1
  simpa only [uRow_point,atX] using! he

theorem common_w (h : S.HasSignedRows C a D) (hc : c ≠ e) :
    CostsAtMost (fun w => ∑ t ∈ T, ∑ m, S.atX C a t
      (fun l => S.wFree C a (frames w) c e l m I Finset.univ (S.state C a (frames w) p)))
      (((k:ℝ)^2+T.card) * (D*q*k*(k+load q k))) := by
  have he := (CostsAtMost.array T (S.Bline C a 0) (S.wRow C a p I c e)).mono
    (h p I c e hc T).2
  simpa only [wRow_point,atX] using! he

theorem common_a (h : S.HasRows C a D) (hc : c ≠ e) :
    CostsAtMost (fun w => ∑ t ∈ T, ∑ m, S.atX C a t
      (fun l => S.aFree C a c e l m I (S.state C a (frames w) p)))
      (((k:ℝ)^2+T.card) * (D*(k:ℝ)^3*load q k)) := by
  obtain ⟨J,hJ⟩ := S.direction_bound C a 0 T
  have he := hJ (fun (u : Fin k × Pair k) y => S.aRow C a p I c e (u.1,y) u.2)
  have ht := (h p I c e hc J).1
  have ha := CostsAtMost.array T (S.Bline C a 0) (S.aRow C a p I c e)
  simp only [Fintype.sum_prod_type] at he ht ha
  have hb := ha.mono (he.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  simpa only [aRow_point,atX,Fintype.sum_prod_type] using! hb

theorem common_v (h : S.HasRows C a D) (hc : c ≠ e) :
    CostsAtMost (fun w => ∑ t ∈ T, S.atX C a t (fun l => S.vRow C a p I c e l w))
      (((k:ℝ)^2+T.card) * (D*(k:ℝ)^2*load q k^2)) := by
  obtain ⟨J,hJ⟩ := S.direction_bound C a 0 T
  have he := hJ (fun x y => S.vRow C a p I c e (x,y))
  exact (CostsAtMost.pair T (S.Bline C a 0) (S.vRow C a p I c e)).mono
    (he.trans (mul_le_mul_of_nonneg_left (h p I c e hc J).2 (by positivity)))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
