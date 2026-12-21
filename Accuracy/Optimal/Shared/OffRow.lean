import Accuracy.Optimal.Precision.CutRows

/-! # The three off-diagonal rows on a complete interval -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision.Setting
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan

private theorem three {X : Type} [Fintype X] (u v w : X → ℂ) :
    weight (u+v+w) ≤ 4*(weight u + weight v + weight w) := by
  linarith only [weight_add_le (u+v) w,weight_add_le u v,weight_nonneg w]

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (I : Finset (Fin q))
  {V : CMatrix (Tape k q)} {M N : ℝ} (hc : c ≠ e) (h : S.Large)
  (f : S.HasFront C a V M) (b : S.HasBack C a V N)

include hc h f b

theorem fullOff_rare (l : Pair k) :
    Rare q 36 (S.takeTape C a false V) (S.fullOff C a F c e (S.state C a F p) I l) := by
  have hs := h.size
  have ht := hs.two.trans hs.order
  have h1 := Rare.sum (n:=42) hs.slots ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))
    (fun i _ => f.rare p F c e hc i l)
  have h2 := Rare.sum_all (n:=42) hs.slots (le_of_eq (Fintype.card_fin q))
    (fun i => b.rareFirst p F c e hc I i l)
  have h3 := Rare.sum_all (n:=42) hs.slots (le_of_eq (Fintype.card_fin q))
    (fun i => b.rareLast p F c e hc I i l)
  exact ((h1.add h2 ht).add (h3.lower hs.slots (by decide)) ht).lower hs.slots (by decide)

omit h f b in
theorem fullOff_energy (_h : S.Large) (f : S.HasFront C a V M) (b : S.HasBack C a V N) :
    (∑ l, weight (S.fullOff C a F c e (S.state C a F p) I l)) ≤
      4 * ((∑ i ∈ I, ∑ l, weight (S.frontA C a F c e (S.state C a F p) i l)) +
        2 * q * (N * I.card / k)) := by
  let v := S.state C a F p
  let u l := ∑ i ∈ I, S.frontA C a F c e v i l
  let w l := ∑ i, S.backFirst C a F c e v I i l
  let z l := ∑ i, S.backLast C a F c e v I i l
  have hu : (∑ l, weight (u l)) = ∑ i ∈ I, ∑ l, weight (S.frontA C a F c e v i l) :=
    row_weight atA_inj (F := (S.law C a F).filtration) (fun l i _ => f.last p F c e hc i l)
  have hw : (∑ l, weight (w l)) ≤ q * (N*I.card/k) := by
    unfold w
    rw [row_weight atA_inj (F := (S.law C a F).filtration)
      (fun l i _ => b.first p F c e hc I i l)]
    refine (Finset.sum_le_sum fun i _ => b.costFirst p F c e hc I i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hz : (∑ l, weight (z l)) ≤ q * (N*I.card/k) := by
    unfold z
    rw [row_weight atB_inj (F := (S.law C a F).filtration)
      (fun l i _ => b.last p F c e hc I i l)]
    refine (Finset.sum_le_sum fun i _ => b.costLast p F c e hc I i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (Finset.sum_le_sum fun l _ => three (u l) (w l) (z l)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,hu,add_assoc,
    mul_assoc 2, two_mul ((q:ℝ) * (N*I.card/k))]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hw hz)) (by norm_num)

end QuantumSwitch.Accuracy.Optimal.Precision.Setting
