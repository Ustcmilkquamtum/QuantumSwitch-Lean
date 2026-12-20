import Accuracy.Lower.Rare.GapLists
import Accuracy.Lower.Rare.SwitchFlags

/-!
# Summing the residual mass over the complete set of patterns

Only swapped clean positions are charged in the Gram estimate. Extending
the nonnegative errors to all n² pairs keeps the bookkeeping separate
from any decisions based on the flags.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Experiment

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (mask positions)
open QuantumSwitch.Paper.Lower.Pattern (tracks tracks_sum)
open QuantumSwitch.Paper.Lower.Environment (trivial_loss)

variable {k n r a d : ℕ} [NeZero k] (G : Experiment k r n)
    (C : Protocol k n) (ω : Pattern n) (j : ℕ)

def losses (ω : Pattern n) : ℝ := G.loss C j 1 ω + G.loss C j 0 ω

theorem losses_nonneg : 0 ≤ G.losses C j ω :=
  add_nonneg (G.loss_nonneg ω C j 1) (G.loss_nonneg ω C j 0)

theorem loss_le (b : Bit) : G.loss C j b ω ≤ G.losses C j ω := by
  unfold losses
  fin_cases b
  · exact le_add_of_nonneg_left (G.loss_nonneg ω C j 1)
  · exact le_add_of_nonneg_right (G.loss_nonneg ω C j 0)

def charge : ℝ :=
  ∑ s : Fin n, ∑ t : Fin n, G.losses C j (changed s t ω)

theorem charge_nonneg : 0 ≤ G.charge C ω j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.losses_nonneg C _ j

theorem charge_sum :
    ∑ ω, G.charge C ω j = (n:ℝ)^2 * ∑ ω, G.losses C j ω := by
  have he (s t : Fin n) : ∑ ω, G.losses C j (changed s t ω) = ∑ ω, G.losses C j ω :=
    Equiv.sum_comp (changeEquiv s t) (G.losses C j)
  unfold charge
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Pattern n)) (t := Finset.univ (α := Fin n)),he]
  simp [sq,mul_assoc]

theorem discarded_charge (b : Bit) (ha : (positions G.D clean ω).card = a+1)
    (hd : (positions G.Dᶜ clean ω).card = d+1) :
    (tracks _ _ (separated ω G.D) ha hd).discarded G.N.embedding (G.gaps C ω b) j ≤
      rate G.N.η ^ 2 * G.charge C ω j := by
  let L := tracks _ _ (separated ω G.D) ha hd
  let f (s t : Fin n) := G.loss C j b (switched ω s t)
  have h1 : L.discarded G.N.embedding (G.gaps C ω b) j ≤
      ∑ p, ∑ q, rate G.N.η ^ 2 * f (L.left p) (L.right q) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => G.gap_loss ω C j b ha hd p q
  refine h1.trans ?_
  simp only [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show (∑ p, ∑ q, f (L.left p) (L.right q)) =
      ∑ s ∈ positions G.D clean ω, ∑ t ∈ positions G.Dᶜ clean ω, f s t from
    tracks_sum _ _ (separated ω G.D) ha hd f]
  calc
    _ ≤ ∑ s ∈ positions G.D clean ω, ∑ t ∈ positions G.Dᶜ clean ω,
        G.losses C j (changed s t ω) := by
      refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
      rw [changed_clean s t ω (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2]
      exact G.loss_le C _ j b
    _ ≤ _ := by
      unfold charge
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (positions G.D clean ω))
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => G.losses_nonneg C _ j))
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => G.losses_nonneg C _ j)

theorem loss_trivial (D : Positions n) (b : Bit) :
    ∑ ω, cleanLoss C G.N D (G.state C b) j ω ≤ 1 := by
  rw [← G.state_weight C b,← FlagWindow.mask_total C Prod.fst (G.state C b)]
  exact Finset.sum_le_sum fun _ _ => trivial_loss _ _ _ _

end QuantumSwitch.Accuracy.Lower.Rare.Experiment
