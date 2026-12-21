import Accuracy.Optimal.Precision.SlotScale

/-! # Consecutive blocks of the query schedule -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

structure Segments (q k : ℕ) where
  chunk : Fin k → Finset (Fin q)
  prior : Fin k → Finset (Fin q)
  limit : ∀ b, ((chunk b).card : ℝ) ≤ 2*k*load q k
  before : ∀ b t, t ∈ chunk b → prior b ⊆ Finset.Iio t
  split : ∀ b t, t ∈ chunk b → Disjoint (prior b) (chunk b) ∧
    prior b ∪ (chunk b ∩ Finset.Iic t) = Finset.Iic t
  total : ∀ f : Fin q → ℝ, (∑ b, ∑ t ∈ chunk b, f t) = ∑ t, f t

theorem segments {q k : ℕ} (hs : SlotScale q k) : Nonempty (Segments q k) := by
  let n := q/k+1
  have hn : 0 < n := Nat.succ_pos _
  have hk : 0 < k := lt_of_lt_of_le (by decide) hs.large
  have hnq : q < k*n := by
    unfold n
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt q hk
    have := Nat.mod_add_div q k
    omega
  let index (t : Fin q) : Fin k :=
    ⟨t.val / n,(Nat.div_lt_iff_lt_mul hn).mpr (t.isLt.trans hnq)⟩
  have hmono : Monotone index := fun _ _ h => Nat.div_le_div_right h
  let chunk (b : Fin k) := Finset.univ.filter (fun t => index t = b)
  let prior (b : Fin k) := Finset.univ.filter (fun t => index t < b)
  have hc (b : Fin k) (t : Fin q) : t ∈ chunk b ↔ index t = b := by simp [chunk]
  have hp (b : Fin k) (t : Fin q) : t ∈ prior b ↔ index t < b := by simp [prior]
  have hbefore (b : Fin k) (t : Fin q) (ht : t ∈ chunk b) : prior b ⊆ Finset.Iio t := by
    intro i hi
    apply Finset.mem_Iio.mpr
    apply lt_of_not_ge
    intro h
    exact (hp b i |>.mp hi).not_ge ((hc b t |>.mp ht) ▸ hmono h)
  refine ⟨⟨chunk,prior,?_,hbefore,?_,?_⟩⟩
  · intro b
    have hsize : (chunk b).card ≤ n := by
      rw [← Finset.card_range n]
      refine Finset.card_le_card_of_injOn (fun t : Fin q => t.val % n)
        (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ hn)) ?_
      intro t ht i hi he
      have hu : t.val / n = i.val / n :=
        congrArg Fin.val (((hc b t).mp ht).trans ((hc b i).mp hi).symm)
      change t.val % n = i.val % n at he
      apply Fin.ext
      exact (Nat.mod_add_div t.val n).symm.trans (by rw [he,hu,Nat.mod_add_div])
    have hdiv : ((q / k : ℕ) : ℝ) ≤ k*load q k := by
      apply (mul_le_mul_iff_left₀ hs.pos).mp
      have h : ((q / k : ℕ) : ℝ) * k ≤ q := by exact_mod_cast Nat.div_mul_le_self q k
      exact h.trans_eq (hs.amount.trans (by ring))
    refine (Nat.cast_le.mpr hsize).trans ?_
    rw [show n = q/k+1 from rfl,Nat.cast_add,Nat.cast_one]
    linarith [one_le_mul_of_one_le_of_one_le hs.base hs.one]
  · intro b t ht
    constructor
    · exact Finset.disjoint_left.mpr fun i hi hh => ((hp b i).mp hi).ne ((hc b i).mp hh)
    · ext i
      rw [Finset.mem_union,Finset.mem_inter]
      constructor
      · rintro (h|⟨_,h⟩)
        · exact Finset.mem_Iic.mpr (Finset.mem_Iio.mp (hbefore b t ht h)).le
        · exact h
      · intro h
        have he : index i ≤ b := (hmono (Finset.mem_Iic.mp h)).trans_eq ((hc b t).mp ht)
        exact he.lt_or_eq.imp (hp b i).mpr fun hh => ⟨(hc b i).mpr hh,h⟩
  · intro f
    simp only [chunk,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp

end QuantumSwitch.Accuracy.Optimal.Precision
