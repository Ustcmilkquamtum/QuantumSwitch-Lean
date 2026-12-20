import Accuracy.Allocation.Raw
import Accuracy.Allocation.Model
import Accuracy.Allocation.Tests

/-! # Transfer identity and integration by parts for the two-color response -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {Z : CMatrix (Pair I)}

theorem weight_site (hz : ‖Z‖ ≤ 1/2) (X Y : Retained I m) (i : Fin m) (α β : Pair I) :
    ((Matrix.single α β (Fintype.card (Pair I) : ℂ)⁻¹ ⊗ₖ
      site (1 : CMatrix (Letter I)) ((L Z)⁻¹ * unit 0 1 α β * (L Z)⁻¹) i) *
      weighted Z Y * (weighted Z X)ᴴ).trace =
      (Fintype.card (Pair I) : ℂ)⁻¹ * rawCross X Y (site (Γ Z) (unit 0 1 α β) i) β α := by
  rw [weight_dual,power_site,site_power,Matrix.mul_one,L_square hz,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Score.mul_inv (L_pos hz),Matrix.one_mul,Matrix.mul_assoc,
    Score.inv_mul (L_pos hz),Matrix.mul_one,Matrix.trace_single_mul,smul_eq_mul]

theorem raw_sum_entry (X Y : Retained I m) (P : Fin m → CMatrix (Words m (Letter I)))
    (α β : Pair I) :
    rawCross X Y (∑ t, P t) β α = ∑ t, rawCross X Y (P t) β α := by
  have he (T : CMatrix (Pair I)) :
      (T * rawCross X Y (∑ t, P t)).trace = ∑ t, (T * rawCross X Y (P t)).trace := by
    have hh : T ⊗ₖ (∑ t, P t) = ∑ t, T ⊗ₖ P t := by
      ext
      simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
    simp only [raw_dual,hh,Matrix.sum_mul,Matrix.trace_sum]
  simpa only [Matrix.trace_single_mul,one_smul] using he (Matrix.single α β 1)

theorem transfer [Nonempty I] (X Y : Retained I m) (x : Raw (Pair I))
    (hx : ‖scaled x‖ ≤ 1/2) :
    score (rawResponse X Y) x =
      pair (over (scaled x) 0 1 Finset.univ) (weighted (scaled x) X) (weighted (scaled x) Y) := by
  rw [(raw_jet X Y x).score_eq]
  simp only [raw_sum_entry,pair,over,component,Matrix.sum_mul,Matrix.trace_sum,weight_site hx,
    ← Finset.mul_sum]
  have he (P : Pair I → Pair I → Fin m → ℂ) :
      (∑ i, ∑ α, ∑ β, P α β i) = ∑ α, ∑ β, ∑ i, P α β i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_inv_mul]

variable {T : Register} {H : History} {C : Layout I T}
  {W : CMatrix (Pair I) → SlotsMap I T H}

def total (C : Layout I T) (Q : SlotsMap I T H) (Z : CMatrix (Pair I)) :=
  ∑ j, pair (over Z 0 1 Finset.univ) (h C Q 0 j) (h C Q 1 j)

theorem response_ibp [Nonempty I] (hf : factorized C W) {δ b p : ℝ} (hd : 0 ≤ δ)
    (ht : ∀ Z, ‖Z‖ ≤ 1/2 → traceNorm (response C (W Z) -
      ((p : ℂ) / Fintype.card (Pair I)) • Zᵀ) ≤ δ)
    (hb : ∀ Z, ‖Z‖ ≤ 1/2 → total C (W Z) Z ≤ b) :
    p ≤ b + 1024 * δ := by
  obtain ⟨R,hR⟩ := hf
  let f (j : H.J) := rawResponse (R 0 j) (R 1 j)
  have hs (j : H.J) (_ : j ∈ Finset.univ) : Smooth (f j) := raw_smooth _ _
  refine Score.compare (smooth_flagTarget p) (smooth_sum hs) hd ?_ ?_ ?_
  · intro x hx
    have he : response C (W (scaled x)) = ∑ j, f j x := by
      unfold response
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hR _ hx,hR _ hx]
      exact weight_eq hx _ _
    rw [distance_rev,← he]
    exact ht _ hx
  · intro x _
    exact (flagTarget_score p x).ge
  · intro x hx
    rw [score_sum hs]
    refine le_trans (le_of_eq ?_) (hb _ hx)
    unfold total
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR _ hx,hR _ hx]
    exact transfer _ _ _ hx

end QuantumSwitch.Accuracy.Allocation
