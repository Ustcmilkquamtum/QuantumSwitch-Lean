import Accuracy.Optimal.Precision.OrderSplit

/-! # Cutting the BA double sum at a B mark

The last A change at the cutting position is present. The B change
at that position is omitted.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

set_option maxHeartbeats 500000

namespace OrderSplit

variable {q : ℕ} {Y : Type} [AddCommMonoid Y] (I : Finset (Fin q)) (t : Fin q)

theorem cut_one (f : Fin q → Y) :
    (∑ r ∈ Finset.Iio t, f r) + f t = ∑ r ∈ Finset.Iic t, f r := by
  have he : Finset.Iic t = insert t (Finset.Iio t) := by ext; simp [le_iff_eq_or_lt]
  rw [he, Finset.sum_insert (by simp),add_comm]

theorem earlier_first (s : Fin q) (h : s ≤ t) (f : Fin q → Y) :
    (∑ r ∈ Finset.Iic t, f r) =
      (∑ r ∈ Finset.Iio s, f r) + f s +
      ∑ r ∈ Finset.Iic t, if s < r then f r else 0 := by
  rw [cut_one,← Finset.sum_filter,← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_Iic,Finset.mem_filter]
    omega
  · rw [Finset.disjoint_left]
    simp
    exact fun _ ha _ => ha

theorem earlier_last (s : Fin q) (h : s ≤ t) (f : Fin q → Y) :
    (∑ r ∈ Finset.Iio t, f r) =
      (∑ r ∈ Finset.Iio s, f r) +
      ∑ r ∈ Finset.Iio t, if s ≤ r then f r else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_Iio,Finset.mem_filter]
    omega
  · rw [Finset.disjoint_left]
    simp
    exact fun _ ha _ => ha

theorem past_first (f : Fin q → Fin q → Y) :
    (∑ s ∈ I ∩ Finset.Iic t, ∑ r ∈ Finset.Iic t, if s < r then f s r else 0) =
      ∑ r ∈ Finset.Iic t, ∑ s ∈ I ∩ Finset.Iio r, f s r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_filter]
  congr 1
  replace hr := Finset.mem_Iic.mp hr
  ext i
  simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_Iic,Finset.mem_Iio]
  grind

theorem past_last (f : Fin q → Fin q → Y) :
    (∑ s ∈ I ∩ Finset.Iic t, ∑ r ∈ Finset.Iio t, if s ≤ r then f s r else 0) =
      ∑ r ∈ Finset.Iio t, ∑ s ∈ I ∩ Finset.Iic r, f s r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_filter]
  congr 1
  replace hr := Finset.mem_Iio.mp hr
  ext i
  simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_Iic]
  grind

theorem current (f g : Fin q → Fin q → Y) :
    (∑ s ∈ I ∩ Finset.Iic t, ((∑ r ∈ Finset.Iio t, (f s r + g s r)) + f s t)) =
      (((∑ s ∈ I ∩ Finset.Iic t, ∑ r ∈ Finset.Iio s, (f s r + g s r)) +
        (∑ r ∈ Finset.Iic t, ∑ s ∈ I ∩ Finset.Iio r, f s r)) +
        (∑ r ∈ Finset.Iio t, ∑ s ∈ I ∩ Finset.Iic r, g s r)) +
        ∑ s ∈ I ∩ Finset.Iic t, f s s := by
  rw [← past_first,← past_last]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have ht := Finset.mem_Iic.mp (Finset.mem_inter.mp hs).2
  rw [Finset.sum_add_distrib,add_right_comm _ _ (f s t),cut_one,
    earlier_first t s ht,earlier_last t s ht,Finset.sum_add_distrib]
  ac_rfl

theorem previous (hi : I ⊆ Finset.Iic t) (f g : Fin q → Fin q → Y) :
    (∑ s ∈ I, ∑ r, (f s r + g s r)) =
      ((∑ s ∈ I ∩ Finset.Iic t, ((∑ r ∈ Finset.Iio t, (f s r+g s r)) + f s t)) +
       (∑ s ∈ I ∩ Finset.Iic t, g s t)) +
       (∑ r ∈ Finset.Ioi t, (∑ s ∈ I ∩ Finset.Iio r, f s r)) +
       (∑ r ∈ Finset.Ioi t, (∑ s ∈ I ∩ Finset.Iic r, g s r)) := by
  have h1 (r : Fin q) (hr : r ∈ Finset.Ioi t) : I ∩ Finset.Iio r = I := by
    exact Finset.inter_eq_left.mpr fun i h => Finset.mem_Iio.mpr
      ((Finset.mem_Iic.mp (hi h)).trans_lt (Finset.mem_Ioi.mp hr))
  have h2 (r : Fin q) (hr : r ∈ Finset.Ioi t) : I ∩ Finset.Iic r = I := by
    exact Finset.inter_eq_left.mpr fun i h => Finset.mem_Iic.mpr
      ((Finset.mem_Iic.mp (hi h)).trans (Finset.mem_Ioi.mp hr).le)
  have ef : (∑ r ∈ Finset.Ioi t, (∑ s ∈ I ∩ Finset.Iio r, f s r)) =
      ∑ s ∈ I, ∑ r ∈ Finset.Ioi t, f s r := by
    rw [Finset.sum_comm (s := I)]
    exact Finset.sum_congr rfl fun r hr => by rw [h1 _ hr]
  have eg : (∑ r ∈ Finset.Ioi t, (∑ s ∈ I ∩ Finset.Iic r, g s r)) =
      ∑ s ∈ I, ∑ r ∈ Finset.Ioi t, g s r := by
    rw [Finset.sum_comm (s := I)]
    exact Finset.sum_congr rfl fun r hr => by rw [h2 _ hr]
  rw [ef,eg,Finset.inter_eq_left.mpr hi]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [all t]
  simp only [Finset.sum_add_distrib]
  ac_rfl

end OrderSplit

end QuantumSwitch.Accuracy.Optimal.Precision
