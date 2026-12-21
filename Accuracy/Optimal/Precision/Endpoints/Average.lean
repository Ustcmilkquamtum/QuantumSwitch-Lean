import Accuracy.Optimal.Precision.Endpoints.Edge
import Accuracy.Optimal.Precision.SlotScale

/-! # An integrated endpoint bound for either chronological order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

open World Target PhysicalPlan Capture

variable [NeZero k] [NeZero K] (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

omit [NeZero k] in
theorem absorb (s : SlotScale q k) {D : ℝ} (hD : 0 ≤ D) :
    ((k:ℝ)*(k:ℝ)⁻¹^2) * (D*k*load q k*(k+load q k)) ≤ D * scale k q := by
  have hk := s.pos
  calc
    _ = D * load q k * (k + load q k) := by field_simp
    _ ≤ D * load q k ^ 2 * (k + load q k) := by
      have hl := s.pos_load
      gcongr
      nlinarith only [s.one]
    _ = _ := by unfold scale; ring

theorem lens_cost (s : SlotScale q k) {D : ℝ} (hD : 0 ≤ D)
    (M : MarkArray k (Hidden k (S.privateSpace C a))) (p : Trial K)
    (u : World k K → Pair k → S.Evidence C a → ℂ)
    (h : CostsAtMost (fun w => ∑ m, weight (u w m)) (D*k*load q k*(k+load q k)))
    (he : ∀ w m, S.full C a (M m) *ᵥ S.state C a (frames w) p = (k:ℂ)⁻¹ • u w m)
    (L : Lens K) (c : Bit) :
    (Film.act (MarkArray.endpoint M) (L.strip c
      ((S.capture C a).wave S.G S.O p).field)).mass ≤ D * scale k q := by
  apply CostsAtMost.mass
  refine ((h.mul (by positivity : 0 ≤ ((k:ℝ)*(k:ℝ)⁻¹^2))).mono (absorb s hD)).reduce ?_
  intro w
  rw [Film.act_at,Lens.strip_at]
  refine (row_lens M _ (L.iso c w) _).trans ?_
  change (k:ℝ) * ∑ m, weight (S.full C a (M m) *ᵥ S.state C a (frames w) p) ≤ _
  simp only [he,weight_scale,norm_inv,Complex.norm_natCast,← Finset.mul_sum,mul_assoc]
  exact le_rfl


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
