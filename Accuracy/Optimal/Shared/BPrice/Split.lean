import Accuracy.Optimal.Shared.BPrice.Marginals

/-! # Exact decompositions of the incoming and outgoing positive tests -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

theorem test_decomposition (T : Fin k → Fin k → CMatrix (S.Evidence C a))
    (M : (S.staged C a).tapes.mid s → Fin k → Fin k → CMatrix (S.Evidence C a))
    (h : ∀ y z, reduced S C a s F (T y z) = ∑ n, M n y z)
    (v : Fin k → S.Evidence C a → ℂ)
    (hv : ∀ y, (S.law C a F).filtration.Past (atB s) (v y)) :
    testLine T v = ∑ n, testLine (M n) v := by
  rw [← testLine_sum]
  unfold testLine
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [reduced_overlap S C a s F (hv y) (hv z),h]

theorem X_test (v : Fin k → S.Evidence C a → ℂ)
    (hv : ∀ y, (S.law C a F).filtration.Past (atB s) (v y)) :
    testLine (S.grpLine C a false s e 0) v =
      ∑ n, testLine (Xline S C a e s F n) v := by
  refine test_decomposition S C a s F _ _ (fun y z => ?_) v hv
  simp only [Setting.grpLine,ite_true,reduced_piece,X_eq]

theorem Y_test (v : Fin k → S.Evidence C a → ℂ)
    (hv : ∀ y, (S.law C a F).filtration.Past (atB s) (v y)) :
    testLine (S.grpLine C a false s e 1) v =
      ∑ n, testLine (Yline S C a e s F n) v := by
  refine test_decomposition S C a s F _ _ (fun y z => ?_) v hv
  simp only [Setting.grpLine,ite_eq_right (show (1:Bit) ≠ 0 by decide),reduced_piece,Y_eq]

theorem joint_test (f : Pair k → S.Evidence C a → ℂ)
    (hf : ∀ p, (S.law C a F).filtration.Past (atB s) (f p)) :
    grid (tab S C a e s) f = ∑ n, grid (J S C a e s F n) f := by
  rw [← grid_sum]
  unfold grid
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [reduced_overlap S C a s F (hf p) (hf r),tab,reduced_piece]
  simp only [joint_eq]

theorem incoming (v : Fin k → S.Evidence C a → ℂ)
    (hv : ∀ y, (S.law C a F).filtration.Past (atB s) (v y)) :
    testLine (S.portX C a F e s) v ≤ 12 * testLine (S.Bline C a 0 s) v := by
  rw [Setting.panel_B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.grpLine_le C a e s false 0 v)
    (by norm_num : (0:ℝ) ≤ 12))
  have he : S.portX C a F e s = fun y z => ∑ n, V S C a e s F n y z :=
    funext fun y => funext fun z => port_sum S C a e s F y z
  rw [X_test S C a e s F v hv,he,testLine_sum _ (V S C a e s F),Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    entry_lower _ _ _ (Q_large S C a s n) (U_nonneg S C a e s F n)
      (V_nonneg S C a e s F n) v

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
