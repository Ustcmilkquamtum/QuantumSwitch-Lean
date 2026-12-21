import Accuracy.Optimal.Precision.LocalBound
import Accuracy.Optimal.Precision.Rare
import Accuracy.Optimal.Precision.Pieces
import Accuracy.Optimal.Precision.SectorTail

/-!
# Cost of one A mark outside a first-row sector

The B cutoff commutes with every mark on the A list. For a cutoff
on the A list, the larger sector absorbs the single changed letter.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem markA_bound (hz : Bound 1 Z) :
    Bound (‖fee K S.B‖^2) (S.markA C a c e s l m Z) := by
  rw [markA_piece]
  have hu := LocalBound.moving c e (LocalBound.tensor
    (LocalBound.unitEntry_bound l) (LocalBound.unitEntry_bound m) (by norm_num)) (by norm_num)
  have ht : Bound 1 (atSite s (stripCell c e (columnUnit l) (columnUnit m))) := by
    have h1 : Bound ((1:ℝ)^2) (stripCell c e (columnUnit l) (columnUnit m)) :=
      LocalBound.exposed (hu.mono (by norm_num)) (by norm_num)
    simpa only [one_pow] using! LocalBound.at_site s (by norm_num : (0:ℝ) ≤ 1) h1
  have hh := (adjoin.bound (S.sheet C a true) (LocalBound.tensor ht hz (by norm_num))).scalar
    (fee K S.B)
  simpa only [one_mul,mul_one] using! hh

theorem markA_right (P : CMatrix (Tape k q)) :
    S.takeTape C a false P * S.markA C a c e s l m Z =
      S.markA C a c e s l m Z * S.takeTape C a false P := by
  let D := atSite s (aUnit K S.B c e l m)
  change attach C _ ((S.staged C a).rightTape (fun _ => P)) 1 *
      attach C _ (leftTape C (S.campaign a) D) Z =
    attach C _ (leftTape C (S.campaign a) D) Z *
      attach C _ ((S.staged C a).rightTape (fun _ => P)) 1
  simp only [attach,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,split_commute]

variable {P Q : CMatrix (Tape k q)} {b : Bit} {H : ℝ}
    {v : S.Evidence C a → ℂ} {n : ℕ}

theorem markA_sector (g : GoodTape b H P Q) :
    S.takeTape C a true Q * S.markA C a c e s l m Z * S.takeTape C a true P =
      S.markA C a c e s l m Z * S.takeTape C a true P := by
  have he : S.markA C a c e s l m Z =
      S.board C a true (atSite s (aUnit K S.B c e l m)) Z :=
    (S.boardA C a Z _).symm
  rw [he,board_tape,board_tape,board_mul,board_mul,board_mul,g.single,Matrix.one_mul]

theorem rare_mark_right (hs : SlotScale q k) (hf : ‖fee K S.B‖ ≤ q)
    (hp : IsStarProjection P) (hz : Bound 1 Z)
    (h : Rare q (n+2) (S.takeTape C a false P) v) :
    Rare q n (S.takeTape C a false P) (S.markA C a c e s l m Z *ᵥ v) :=
  h.parallel hs.slots (S.markA_right C a c e s l m Z P) (S.take_proj C a false hp)
    ((S.markA_bound C a c e s l m Z hz).mono (pow_le_pow_left₀ (norm_nonneg _) hf _))

theorem rare_mark_left (hs : SlotScale q k) (hf : ‖fee K S.B‖ ≤ q)
    (g : GoodTape b H P Q) (hz : Bound 1 Z)
    (h : Rare q (n+2) (S.takeTape C a true P) v) :
    Rare q n (S.takeTape C a true Q) (S.markA C a c e s l m Z *ᵥ v) :=
  h.carry hs.slots (S.markA_sector C a c e s l m Z g) (S.take_proj C a true g.after)
    ((S.markA_bound C a c e s l m Z hz).mono (pow_le_pow_left₀ (norm_nonneg _) hf _))

omit [NeZero k] [NeZero K] in
theorem ideal_unit : Bound 1 (1 : CMatrix (Fin k)) := iso_bound (by simp)

theorem rare_aFree (I : Finset (Fin q)) (hs : SlotScale q k) (hf : ‖fee K S.B‖ ≤ q)
    (hp : IsStarProjection P) (h : Rare q (n+4) (S.takeTape C a false P) v) :
    Rare q n (S.takeTape C a false P) (S.aFree C a c e l m I v) :=
  Rare.sum hs.slots ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    (fun i _ => S.rare_mark_right C a c e i l m 1 hs hf hp ideal_unit h)

theorem rare_rowA (hs : SlotScale q k) (hf : ‖fee K S.B‖ ≤ q)
    (hp : IsStarProjection P) (h : Rare q (n+4) (S.takeTape C a false P) v) :
    Rare q n (S.takeTape C a false P) (S.rowA C a c e s l *ᵥ v) := by
  rw [rowA,Matrix.smul_mulVec,Matrix.sum_mulVec]
  exact (Rare.sum_all hs.slots hs.indices
    (fun j => S.rare_mark_right C a c e s l j (columnUnit j) hs hf hp
      (LocalBound.unitEntry_bound j) h)).scale (by
        rw [norm_inv,Complex.norm_natCast]; exact inv_le_one_of_one_le₀ hs.base)

theorem rare_uFree (I : Finset (Fin q)) (hs : SlotScale q k) (hf : ‖fee K S.B‖ ≤ q)
    (hp : IsStarProjection P) (h : Rare q (n+6) (S.takeTape C a false P) v) :
    Rare q n (S.takeTape C a false P) (S.uFree C a c e l I v) :=
  Rare.sum hs.slots ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    (fun i _ => S.rare_rowA C a c e i l hs hf hp h)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
