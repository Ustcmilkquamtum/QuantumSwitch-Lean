import QuantumSwitch.Haar.Energy

/-! # Gap estimate on a finite family of residual modes -/

open QIT Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K]
  {ι : K ↪ E} {S : Finset ℝ} {F : ℝ → Func E}

def mass (f : Func E) : ℝ := ∫ V, ‖f V‖^2 ∂unitaryHaarMeasure

theorem mass_nonneg (f : Func E) : 0 ≤ mass f := integral_nonneg (fun _ => sq_nonneg _)

theorem pairing_mass (f : Func E) : (pairing f f).re = mass f := by
  rw [pairing_sq,Complex.ofReal_re]
  rfl

theorem modes_holo (h : 0 < gap E K) (hs : ∀ s ∈ S, 0 ≤ s)
    (hf : ∀ s ∈ S, Mode ι s (F s)) (p : Poly E K) :
    pairing (evaluate ι p) (fun V => ∑ s ∈ S, F s V) = 0 := by
  rw [pairing_sum (regular_evaluate ι p).continuous S
    (F := F) (fun s ht => (hf s ht).regular.continuous)]
  exact sum_eq_zero fun s ht => (hf s ht).holo h (hs s ht) p

theorem modes_gap (hs : ∀ s ∈ S, 0 ≤ s) (hf : ∀ s ∈ S, Mode ι s (F s)) :
    gap E K * mass (fun V => ∑ s ∈ S, F s V) ≤
      (energy ι (fun V => ∑ s ∈ S, F s V) (fun V => ∑ s ∈ S, F s V)).re := by
  classical
  have hr : ∀ s ∈ S, Regular (F s) := fun s ht => (hf s ht).regular
  have hu := Regular.sum S hr
  have hp (s : ℝ) (ht : s ∈ S) :
      pairing (fun V => ∑ t ∈ S, F t V) (F s) = (mass (F s) : ℂ) := by
    rw [pairing_sum_left S (fun t hu => (hr t hu).continuous) (hr s ht).continuous,
      sum_eq_single_of_mem s ht (fun t hu hne => (hf t hu).orthogonal (hf s ht) hne)]
    exact pairing_sq _
  rw [← pairing_mass, energy_sum _ hu S hr,
    pairing_sum hu.continuous S (fun s ht => (hr s ht).continuous),
    Complex.re_sum,Complex.re_sum,mul_sum]
  refine sum_le_sum fun s ht => ?_
  rw [(hf s ht).weak hu,hp s ht,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hs s ht)) (mass_nonneg _)

theorem energy_residual {f : Func E} (ι : K ↪ E) (hf : Regular f) (p : Poly E K) :
    energy ι (fun V => f V - evaluate ι p V) (fun V => f V - evaluate ι p V) =
      energy ι f f := by
  have hp := regular_evaluate ι p
  rw [energy_sub _ (hf.sub hp) hf hp,energy_holo,sub_zero,← energy_star,
    energy_sub _ hf hf hp,energy_holo,sub_zero,energy_star]

theorem gap_bound {f : Func E} {p : Poly E K} (hr : Regular f)
    (h : 0 < gap E K) (hs : ∀ s ∈ S, 0 ≤ s)
    (hf : ∀ s ∈ S, Mode ι s (F s))
    (he : ∀ V, f V = evaluate ι p V + ∑ s ∈ S, F s V) :
    (∀ q, pairing (evaluate ι q) (fun V => f V - evaluate ι p V) = 0) ∧
    gap E K * mass (fun V => f V - evaluate ι p V) ≤ (energy ι f f).re := by
  have hl : (fun V => f V - evaluate ι p V) = fun V => ∑ s ∈ S, F s V := by
    funext V
    rw [he,add_sub_cancel_left]
  rw [← energy_residual ι hr p,hl]
  exact ⟨modes_holo h hs hf,modes_gap hs hf⟩

end QuantumSwitch.Haar
