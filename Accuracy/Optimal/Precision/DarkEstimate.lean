import Accuracy.Optimal.Precision.DarkScalar
import Accuracy.Optimal.Precision.DarkTests
import Accuracy.Optimal.Precision.DelayedEstimate

/-! # Early dark derivatives in the AB comparison -/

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

theorem earlyB_cost (p : Trial K) {D H M : ℝ} {P Q V W : CMatrix (Tape k q)}
    (hc : c ≠ e) (h : S.Large) (hD : 1 ≤ D) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (d : S.BLocal C a D) (g : S.Sector C a true 1 H P Q)
    (f : S.Sector C a false 1 H V W) (r : S.HasSignedRows C a M) :
    CostsAtMost (fun z => weight (∑ t, S.earlyB C a (frames z) c e
      (S.state C a (frames z) p) t))
      (earlyPrice D (‖fee K S.B‖^2) H (tagCost K) M * scale k q) := by
  have hx := S.common_w C a c e p Finset.univ Finset.univ r hc
  rw [Finset.card_univ,Fintype.card_fin] at hx
  have hy := CostsAtMost.uniform (fun z : World k K =>
    S.dark_y C a (frames z) c e p hc h hH g f)
  have hz := CostsAtMost.uniform (fun z : World k K =>
    S.dark_omitted C a (frames z) c e p hc (S.ordinary_bell C a h.size hH g))
  have ht := (((hx.add hy).add hz).mul (by norm_num : (0:ℝ) ≤ 2)).mul
    (show 0 ≤ D/(k:ℝ)^5 by positivity)
  refine (ht.mono (dark_scalar h.size hD (sq_nonneg _) hH (tagCost_nn K) hM)).reduce fun z => ?_
  have hw := S.earlyB_tests C a (frames z) c e p hc hD d
  simp only [columnBill,Finset.sum_add_distrib] at hw ⊢
  exact hw

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
