import Accuracy.Optimal.Precision.SectorTail
import Accuracy.Optimal.Precision.SlotScale
import Accuracy.Optimal.Precision.DerivativeNorm

/-! # Applying the first-row sector theorem uniformly to changed slots -/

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

variable {H : ℝ} {onA : Bool} {b : Bit} {P Q : CMatrix (Tape k q)}

theorem changed_ordinary (hs : SlotScale q k)
    (h : ∀ (p : Trial K) (F : Frames k K) (r : Fin (2*q)) (M : Box k K),
      Bound (q:ℝ) (Iso.expose M) →
      weight ((1-S.takeTape C a onA P) *ᵥ
        (S.capture C a).emit p (atCall C (fills S.G S.O F) r M)) ≤ ((q:ℝ)^64)⁻¹)
    (p : Trial K) :
    weight ((1-S.takeTape C a onA P) *ᵥ S.state C a F p) ≤ ((q:ℝ)^64)⁻¹ := by
  let s : Fin (2*q) := ⟨0,by have := hs.nat; omega⟩
  let D : Fin (2*q) → Box k K := fills S.G S.O F
  have hi : (Iso.expose (D s))ᴴ * Iso.expose (D s) = 1 := by
    rw [Iso.expose_gram]
    exact fills_iso _ _ _ _
  have he := h p F s (D s) ((iso_bound hi).mono hs.slots)
  have hy : atCall C D s (D s) = source C S.G S.O F := by
    change physical C (update D s (D s)) = physical C D
    rw [update_eq_self]
  change weight ((1-S.takeTape C a onA P) *ᵥ (S.capture C a).emit p (atCall C D s (D s))) ≤ _
    at he
  rw [hy] at he
  exact he

theorem of_tail (hs : SlotScale q k) (g : GoodTape b (H*k*load q k) P Q)
    (h : S.OneChange C a H onA P)
    (ht : H*q*Real.exp (-(k*load q k/H)) ≤ ((q:ℝ)^64)⁻¹) :
    S.Sector C a onA b H P Q := by
  have he (p : Trial K) (F : Frames k K) (r : Fin (2*q)) (M : Box k K)
      (hm : Bound (q:ℝ) (Iso.expose M)) :=
    (h p F r M q (Nat.cast_nonneg _) hm).trans ht
  exact ⟨g,fun p F => S.changed_ordinary C a F hs he p,he⟩

variable (p : Trial K)

theorem Sector.first {S : Setting k K q R} {C : Circuit k K (2*q)} {a : Tag K}
    (g : S.Sector C a onA b H P Q) (p : Trial K) (F : Frames k K)
    (s : Fin q) {M : Box k K} (hm : Bound (q:ℝ) (Iso.expose M)) :
    weight ((1-S.takeTape C a onA P) *ᵥ
      ((S.staged C a).insertA S.G S.O F s M *ᵥ S.state C a F p)) ≤ ((q:ℝ)^64)⁻¹ := by
  have he := g.changed p F (timeA s) M hm
  rw [capture,(S.staged C a).at_A S.G S.O F p s M] at he
  exact he

theorem Sector.last {S : Setting k K q R} {C : Circuit k K (2*q)} {a : Tag K}
    (g : S.Sector C a onA b H P Q) (p : Trial K) (F : Frames k K)
    (s : Fin q) {M : Box k K} (hm : Bound (q:ℝ) (Iso.expose M)) :
    weight ((1-S.takeTape C a onA P) *ᵥ
      ((S.staged C a).insertB S.G S.O F s M *ᵥ S.state C a F p)) ≤ ((q:ℝ)^64)⁻¹ := by
  have he := g.changed p F (timeB s) M hm
  rw [capture,(S.staged C a).at_B S.G S.O F p s M] at he
  exact he

end Setting

def Sectors (K : ℕ) [NeZero K] (c : ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∃ j : ℕ, ∀ {q k : ℕ} [NeZero k],
    j ≤ k → SlotScale q k →
    ∀ S : Setting k K q (radius k q c),
      ∀ (C : Circuit k K (2*q)) (a : Tag K)
        (onA : Bool) (b : Bit), onA = true ∨ b = 1 →
      ∃ P Q, S.Sector C a onA b H P Q

theorem sectors_of_tail (h : GoodTail) (K : ℕ) [NeZero K] {c : ℝ}
    (hc : 0 < c) : Sectors K c := by
  obtain ⟨H,hH,j,hj⟩ := h (monitorCost K c)
    ((by norm_num : (1:ℝ) ≤ 4).trans (monitorCost_ge _ _))
  obtain ⟨i,hi⟩ := exp_allowance H hH 64
  refine ⟨H,hH,max i j,?_⟩
  intro q k _ hk hs S C a onA b hb
  obtain ⟨P,Q,hp,hq⟩ := hj ((le_max_right _ _).trans hk) hs.load
    (monitorCost_bound K hc hs.load) S C a onA b hb
  exact ⟨P,Q,S.of_tail C a hs hp hq (hi ((le_max_left _ _).trans hk) hs)⟩

end QuantumSwitch.Accuracy.Optimal.Precision
