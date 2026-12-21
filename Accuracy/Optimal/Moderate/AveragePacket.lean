import Accuracy.Optimal.Moderate.Charge

/-!
# Average the raw coefficients before varying the private metrics

All subsequent tests are linear in this finite array, so the frame
integral can be taken once. A choice of private square roots need
never be differentiated or integrated.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

open MeasureTheory
variable [NeZero k]

theorem joint_compress (D : Protocol k n) (p : ℝ) (A B : Location k n)
    {V : Basis k × Basis k → Basis k} (hV : Continuous V) (b : Bit) :
    Continuous (fun z : Basis k × Basis k =>
      compress D b (V z) 0 (full D p (A.frame z.1) (B.frame z.2) b 0)) := by
  have hf := continuous_trajectory D _ (joint_fills p A B continuous_fst continuous_snd) b 0
  apply continuous_pi
  rintro ⟨r,h,a,y⟩
  change Continuous (fun z : Basis k × Basis k => ∑ j : Visible k,
    conj (Lower.Frame.Q b (V z) 0 j y) *
      trajectory D (fills p (A.frame z.1) (B.frame z.2)) b 0 (r,h,a,j))
  exact continuous_finsetSum _ fun j _ =>
    ((Location.continuous_Q b 0 j y).comp hV).star.mul ((continuous_apply (r,h,a,j)).comp hf)

theorem joint_raw (D : Protocol k n) (p : ℝ) (A B : Location k n)
    {V : Basis k × Basis k → Basis k} (hV : Continuous V) (b : Bit)
    (e : History D) (r : Pair k) :
    Continuous (fun z : Basis k × Basis k =>
      readPair (physicalKraus D (fills p (A.frame z.1) (B.frame z.2))) b (V z) 0 e r) := by
  have h := (continuous_apply (r.1,e.1,e.2,slot r.2)).comp (joint_compress D p A B hV b)
  simp only [Function.comp_def,full,compressed_packed,packed_slot (C := D) _ e r] at h
  exact h

def framePacket (D : Protocol k n) (p : ℝ) (A B : Location k n)
    (z : Basis k × Basis k) : Packet D :=
  data D p (A.frame z.1) (B.frame z.2)

theorem framePacket_continuous (D : Protocol k n) (p : ℝ) (A B : Location k n) :
    Continuous (framePacket D p A B) := by
  refine continuous_pi fun e => continuous_pi fun m => continuous_pi fun u => ?_
  exact (joint_raw D p A.raw B.raw continuous_snd 0 e.1 (m.1,u.1)).star.mul
    (joint_raw D p A.raw B.raw continuous_fst 1 (e.2,e.1.2) (u.2,m.2))

def averagePacket (D : Protocol k n) (p : ℝ) (A B : Location k n) : Packet D :=
  ∫ z, framePacket D p A B z ∂frames k

theorem framePacket_integrable (D : Protocol k n) (p : ℝ) (A B : Location k n) :
    Integrable (framePacket D p A B) (frames k) :=
  (framePacket_continuous D p A B).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem average_eval (D : Protocol k n) (p : ℝ) (A B : Location k n)
    (L : Packet D →ₗ[ℂ] ℂ) :
    L (averagePacket D p A B) = ∫ z, L (framePacket D p A B z) ∂frames k :=
  (L.toContinuousLinearMap.integral_comp_comm (framePacket_integrable D p A B)).symm

theorem average_bound (D : Protocol k n) (p : ℝ) (A B : Location k n)
    (L : Packet D →ₗ[ℂ] ℂ) {a : ℝ}
    (h : ∀ z, ‖L (framePacket D p A B z)‖ ≤ a) :
    ‖L (averagePacket D p A B)‖ ≤ a := by
  rw [average_eval]
  exact probability_bound _ h

theorem average_sub_bound (D : Protocol k n) (p : ℝ) (A B : Location k n)
    (L : Packet D →ₗ[ℂ] ℂ) {a : ℝ} {w : ℂ}
    (h : ∀ z, ‖L (framePacket D p A B z) - w‖ ≤ a) :
    ‖L (averagePacket D p A B) - w‖ ≤ a := by
  have hi : Integrable (fun z => L (framePacket D p A B z)) (frames k) := frames_integrable (L.continuous_of_finiteDimensional.comp
    (framePacket_continuous D p A B))
  have he := probability_bound (frames k) (f := fun z => L (framePacket D p A B z) - w) h
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  rw [average_eval]
  exact he


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
