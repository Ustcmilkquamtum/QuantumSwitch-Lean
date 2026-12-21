import Accuracy.Optimal.Precision.PhysicalCosts
import Accuracy.Optimal.Precision.ActualRows
import Accuracy.Optimal.Precision.SectorUse

/-! # Specializing the direction estimate at the radius used by the experiment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open Shared

theorem uniform_rows (K : ℕ) [NeZero K] {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∃ k₀ : ℕ, ∀ {k q : ℕ} [NeZero k], k₀ ≤ k →
    ∀ S : Setting k K q (radius k q c), S.B = B → S.Large →
    ∀ (C : Circuit k K (2*q)) (a : Tag K), S.HasRows C a U := by
  obtain ⟨T,hT,j,hj⟩ := directed_rows (monitorCost K c) (monitorCost_ge K c)
  refine ⟨max 1 (‖fee K B‖^2*T),le_max_left _ _,j,?_⟩
  intro k q _ hk S hb h C a
  have hl := h.size.load
  have ht := hj hk hl (monitorCost_bound K hc hl) S C a
    (price q k) (price_pos hl).le (price_long hl) h.allowed.raw
  rw [hb] at ht
  intro p I i j hij J
  obtain ⟨hx,hy⟩ := ht p I i j hij J
  have hL := h.size.pos_load
  exact ⟨hx.trans (by gcongr; exact le_max_right _ _),
    hy.trans (by gcongr; exact le_max_right _ _)⟩

theorem large_setting (K : ℕ) [NeZero K] (B : ℝ) :
    ∃ k₀ : ℕ, ∀ {k q R : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ S : Setting k K q R, S.B = B → Prior.Allowed S.O (price q k) S.G →
    S.Large ∧ 32*(Fintype.card (Tag K):ℝ)*‖fee K S.B‖ ≤ k := by
  obtain ⟨i,hi⟩ := exists_nat_ge (tagCost K)
  obtain ⟨j,hj⟩ := exists_nat_ge ‖fee K B‖
  obtain ⟨l,hl⟩ := exists_nat_ge (32*(Fintype.card (Tag K):ℝ)*‖fee K B‖)
  refine ⟨max (max 2 i) (max j l),?_⟩
  intro k q R _ hk hL S hB hG
  have hs : SlotScale q k := ⟨by omega,hL⟩
  refine ⟨⟨hs,(hi.trans (Nat.cast_le.mpr (show i ≤ k by omega))).trans hs.order,?_,hG⟩,?_⟩
  · rw [hB]
    exact (hj.trans (Nat.cast_le.mpr (show j ≤ k by omega))).trans hs.order
  · rw [hB]
    exact hl.trans (Nat.cast_le.mpr (show l ≤ k by omega))

end QuantumSwitch.Accuracy.Optimal.Precision
