import Accuracy.Blocks.History
import Accuracy.Cut.Costs

/-!
# A starting order with appreciable mass on its own control

The choice may depend on the input. We compare the two controls on a
Bell input before exchanging labels, so the selected outcome has mass
at least one third on the corresponding control.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

def cutoff := min (threshold 20) ((1/60 : ℝ)^2)

theorem cutoff_pos : 0 < cutoff := lt_min (threshold_pos _) (by norm_num)

theorem cutoff_le : cutoff ≤ 1/4 := (min_le_right _ _).trans (by norm_num)

theorem cutoff_small {ε : ℝ} (h : ε ≤ cutoff) : 8 * Real.sqrt ε + 2 * ε ≤ 1/6 := by
  have he : ε ≤ (1/60 : ℝ)^2 := h.trans (min_le_right _ _)
  have hw := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (by norm_num)] at hw
  linarith

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

theorem dominant {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (V : ReferenceIsometry I T) (e : T)
    (hd : 2 ≤ Fintype.card T) (hc : Consecutive label c) (h : c.Simulates ε)
    (hε : 0 < ε) (he : ε ≤ cutoff) :
    ∃ (a : Slots M N → Bool) (s t : Fin 2), 0 < num (other a) Finset.univ ∧
      num a Finset.univ ≤ M+N ∧ Consecutive a c ∧ Simulates a c s ε ∧ s ≠ t ∧
      1/3 ≤ startMass a c V s := by
  obtain ⟨hm,hn⟩ := query_counts hd h (he.trans cutoff_le)
  by_cases hw : 1/3 ≤ startMass label c V 0
  · exact ⟨label,0,1,by rw [num_other]; exact hn,by rw [num_label]; omega,
      hc,left_simulation h,by decide,hw⟩
  · have ht := startMass_add label c V 0
      ⟨Sum.inl (⟨0,hm⟩ : Fin M),Finset.mem_univ _⟩
    have hu : 0 < num (other (other (label (M := M) (N := N)))) Finset.univ := by
      rw [other_other,num_label]; exact hm
    obtain ⟨J,D,d⟩ := exists_routes (other label) c hu
    have hr := d.weight_close (right_simulation h) (by decide : (1 : Fin 2) ≠ 0) hε.le V e
    exact ⟨other label,1,0,hu,by rw [num_other]; omega,(consecutive_other label c).mpr hc,
      right_simulation h,by decide,by linarith [(abs_le.mp hr).1,cutoff_small he]⟩

theorem large (hd : 3 ≤ Fintype.card T) (hc : Consecutive label c)
    (h : c.Simulates ε) (hε : 0 < ε) (he : ε ≤ cutoff) :
    rate 20 / 4 * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ ((M+N : ℕ) : ℝ) := by
  let k := Fintype.card T - 1
  have hk : 2 ≤ k := by unfold k; omega
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨V,f,hf⟩ := reserve (T := T) k 1 (by unfold k; omega)
  obtain ⟨a,s,t,hn,hn',hc',h',ht,hw⟩ := dominant V (f 0) (by omega) hc h hε he
  have hl := large_cut V hn hc' h' ht (hf 0) (by simpa using hk) hw hε
    (he.trans (min_le_left _ _))
  rw [Fintype.card_fin] at hl
  refine le_trans ?_ (hl.trans (Nat.cast_le.mpr hn'))
  have hk' : (Fintype.card T : ℝ) ≤ 2 * k := by
    exact_mod_cast (show Fintype.card T ≤ 2*k by unfold k; omega)
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2
  linarith [mul_le_mul_of_nonneg_left hs (rate_pos 20).le]

end QuantumSwitch.Accuracy.Blocks
