import Accuracy.Optimal.Precision.SectorDelta
import Accuracy.Optimal.Precision.PanelCap
import Accuracy.Optimal.Precision.ProgramPrice

/-! # Uniform bounds for panel tests of nearly supported vectors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {q n : ℕ}

theorem SlotScale.loss (h : SlotScale q k)
    {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (hc : Fintype.card I ≤ q) (hn : 4 ≤ n)
    {P : CMatrix X} {v : I → X → ℂ} (hv : ∀ i, Rare q n P (v i)) :
    2*q*k * (∑ i, weight ((1-P) *ᵥ v i)) ≤ 1 := by
  have h₁ : (2:ℝ) ≤ q := h.two.trans h.order
  have h₂ : (Fintype.card I:ℝ) ≤ q := Nat.cast_le.mpr hc
  have hx := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show weight ((1-P) *ᵥ v i) ≤ ((q:ℝ)^4)⁻¹ from
      (hv i).lower h.slots hn)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hx
  calc
    _ ≤ 2*q*k * (Fintype.card I * ((q:ℝ)^4)⁻¹) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (q:ℝ)*q*q * (q * ((q:ℝ)^4)⁻¹) := by gcongr; exact_mod_cast h.order
    _ = _ := by have := h.slots_pos; field_simp

theorem SlotScale.loss_one (h : SlotScale q k)
    {X : Type} [Fintype X] [DecidableEq X] {P : CMatrix X} {v : X → ℂ}
    (hn : 4 ≤ n) (hv : Rare q n P v) :
    2*q*k * weight ((1-P) *ᵥ v) ≤ 1 := by
  simpa using h.loss (v := fun _ : Unit => v) (by simpa using h.nat) hn (fun _ => hv)

open Moments Transcript World PhysicalPlan

namespace Setting

variable {R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable {H : ℝ} {P Q : CMatrix (Tape k q)} {onA : Bool} {b : Bit}
  (g : S.Sector C a onA b H P Q) (hs : SlotScale q k)
  (hH : 1 ≤ H) (T : Finset (Fin q))

include hs hH

theorem ref_budget (g : S.Sector C a onA 1 H P Q)
    {u : S.Evidence C a → ℂ} (hn : 4 ≤ n)
    (hv : Rare q n (S.takeTape C a onA P) u) :
    (∑ t ∈ T, testReal (S.rPanel C a onA t) u) ≤ 2*(H*k*load q k * weight u + 1) := by
  have hL := hs.pos_load
  exact (S.ref_cap C a onA T g.good (by positivity) u).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.loss_one hn hv)) (by norm_num))

theorem ref_pair_budget (g : S.Sector C a onA 1 H P Q)
    {v : Pair k → S.Evidence C a → ℂ} (hn : 4 ≤ n)
    (hv : ∀ y, Rare q n (S.takeTape C a onA P) (v y)) :
    (∑ t ∈ T, testRef (S.rPanel C a onA t) v) ≤
      2*(H*k*load q k * (∑ y, weight (v y)) + 1) := by
  have hL := hs.pos_load
  exact (S.ref_pair_cap C a onA T g.good (by positivity) v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.loss hs.indices hn hv)) (by norm_num))

include g in
theorem pair_budget {v : Pair k → S.Evidence C a → ℂ} (hn : 4 ≤ n)
    (hv : ∀ y, Rare q n (S.takeTape C a onA P) (v y)) :
    (∑ t ∈ T, testPair (S.panel C a onA b t) v) ≤
      2*(H*k*load q k * (∑ y, weight (v y)) + 1) := by
  have hL := hs.pos_load
  exact (S.pair_cap C a onA T g.good (by positivity) v).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.loss hs.indices hn hv)) (by norm_num))

theorem ordinary_bell (g : S.Sector C a true 1 H P Q) :
    S.OrdinaryBell C a (2*(H+1)) := by
  intro p f
  simp only [rPanel_A]
  have hv : Rare q 64 (S.takeTape C a true P) (S.state C a f p) := g.ordinary p f
  refine (S.ref_budget C a hs hH Finset.univ g (by decide) hv).trans ?_
  rw [state_mass,mul_one]
  nlinarith only [one_le_mul_of_one_le_of_one_le hs.base hs.one]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
