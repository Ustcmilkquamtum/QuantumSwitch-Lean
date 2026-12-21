import Accuracy.Optimal.Shared.BackTransfer

/-! # Uniform last-time, support and norm bounds for the two derivative rows -/

open Matrix QIT Function
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Precision
open Moments Transcript World PhysicalPlan

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem back_a_price (K : ℕ) [NeZero K] {B : ℝ} (_hB : 1 ≤ B) :
    Precision.BackAPrice K B := by
  intro H _
  refine ⟨BackTransfer.rate K B,BackTransfer.rate_ge K B,0,?_⟩
  intro k q R _ _ S hB h C a V W g
  rw [← hB]
  constructor
  · intro p F c e hc I r l
    rw [BackTransfer.first]
    apply Filtration.Last.scale
    refine Filtration.Last.sum _ fun m _ => (S.deltaFirst_mark C a F c e r m).new ?_
    refine S.aFree_past C a F c e l m _ _ hc ?_ (S.state_initial C a F p)
    intro i hi
    have hg := Finset.mem_Iio.mp (Finset.mem_inter.mp hi).2
    unfold atA
    omega
  · intro p F c e hc I r l
    rw [BackTransfer.last]
    apply Filtration.Last.scale
    refine Filtration.Last.sum _ fun m _ => (S.deltaLast_mark C a F c e r m hc).new ?_
    refine S.aFree_past C a F c e l m _ _ hc ?_ (S.state_initial C a F p)
    exact fun i hi => Setting.timeA_earlier _ _ (Finset.mem_Iic.mp (Finset.mem_inter.mp hi).2)
  · intro p F c e _ I r l
    exact BackTransfer.rare S C a c e _ _ l (S.deltaFirst C a F c e r)
      h g.good.before (fun m => S.rare_first C a F c e r m p g h)
  · intro p F c e hc I r l
    exact BackTransfer.rare S C a c e _ _ l (S.deltaLast C a F c e r)
      h g.good.before (fun m => S.rare_last C a F c e r m p g h hc)
  · intro p F c e hc I r
    simp only [BackTransfer.first]
    exact BackTransfer.cost S C a F c e p I _ hc
      (S.normFirst C a F c e r) Finset.inter_subset_left
  · intro p F c e hc I r
    simp only [BackTransfer.last]
    exact BackTransfer.cost S C a F c e p I _ hc
      (S.normLast C a F c e r h.size.load h.allowed hc) Finset.inter_subset_left

end QuantumSwitch.Accuracy.Optimal.Shared
