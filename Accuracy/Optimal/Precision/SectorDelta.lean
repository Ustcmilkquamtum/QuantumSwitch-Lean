import Accuracy.Optimal.Precision.SectorUse
import Accuracy.Optimal.Precision.MarkRarity

/-! # Exponential tails for the differentiated rows -/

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

structure Large : Prop where
  size : SlotScale q k
  tags : tagCost K ≤ q
  fee : ‖fee K S.B‖ ≤ q
  allowed : Prior.Allowed S.O (price q k) S.G

omit [NeZero k] in
theorem Large.budget {S : Setting k K q R} (h : S.Large) :
    tagCost K/k ≤ q :=
  (div_le_self (tagCost_nn K) h.size.base).trans h.tags

def freeD (m : Pair k) (I : Finset (Fin q)) (v : S.Evidence C a → ℂ) :=
  ∑ t ∈ I, S.differences C a F c e m t *ᵥ v

variable (p : Trial K) (I : Finset (Fin q))
    {P Q : CMatrix (Tape k q)} {b : Bit} {H : ℝ} {onA : Bool}

theorem rare_first (g : S.Sector C a onA b H P Q) (h : S.Large) :
    Rare q 64 (S.takeTape C a onA P)
      (S.deltaFirst C a F c e s m *ᵥ S.state C a F p) :=
  g.first p F s (((change_first S.G S.O F c e).each m).mono h.budget)

theorem rare_dark (g : S.Sector C a onA b H P Q) (h : S.Large) :
    Rare q 64 (S.takeTape C a onA P)
      (S.deltaB C a F c e s m *ᵥ S.state C a F p) :=
  g.last p F s (((change_dark F c e).each m).mono h.budget)

theorem rare_last (g : S.Sector C a onA b H P Q) (h : S.Large) (hc : c ≠ e) :
    Rare q 64 (S.takeTape C a onA P)
      (S.deltaLast C a F c e s m *ᵥ S.state C a F p) :=
  g.last p F s (((change_last S.G S.O F c e h.size.load h.allowed hc).each m).mono h.budget)

theorem rare_difference (g : S.Sector C a onA b H P Q) (h : S.Large) (hc : c ≠ e) :
    Rare q 62 (S.takeTape C a onA P)
      (S.differences C a F c e m s *ᵥ S.state C a F p) := by
  rw [differences,Matrix.add_mulVec]
  exact (S.rare_first C a F c e s m p g h).add
    (S.rare_last C a F c e s m p g h hc) (h.size.two.trans h.size.order)

theorem rare_freeD (g : S.Sector C a onA b H P Q) (h : S.Large) (hc : c ≠ e) :
    Rare q 60 (S.takeTape C a onA P)
      (S.freeD C a F c e m I (S.state C a F p)) :=
  Rare.sum h.size.slots ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))
    fun i _ => S.rare_difference C a F c e i m p g h hc

theorem rare_bFree (g : S.Sector C a onA b H P Q) (h : S.Large) :
    Rare q 62 (S.takeTape C a onA P)
      (S.bFree C a F c e m I (S.state C a F p)) :=
  Rare.sum h.size.slots ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))
    fun i _ => S.rare_dark C a F c e i m p g h

theorem rare_plainA (g : S.Sector C a false b H P Q) (h : S.Large) :
    Rare q 60 (S.takeTape C a false P)
      (S.aFree C a c e l m I (S.state C a F p)) :=
  S.rare_aFree C a c e l m I h.size h.fee g.good.before (g.ordinary p F)

theorem rare_plainW (J : Finset (Fin q)) (g : S.Sector C a false b H P Q) (h : S.Large) :
    Rare q 56 (S.takeTape C a false P)
      (S.wFree C a F c e l m I J (S.state C a F p)) :=
  S.rare_uFree C a c e l I h.size h.fee g.good.before (S.rare_bFree C a F c e m p J g h)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
