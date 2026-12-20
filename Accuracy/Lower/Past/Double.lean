import Accuracy.Lower.Past.Packing

/-!
# The two output Bell tests have norm at most two on an earlier list
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse

variable {k n : ℕ} {G : Type} [Fintype G] {s t i j : Fin n}

def dual (k : ℕ) (G : Type) (s t : Fin n) : Module.End ℂ (Wave n (Fin k) G) :=
  (Reverse.Q s t).comp (Reverse.R t)

theorem dual_proj (h : s ≠ t) : Projector (dual k G s t) := by
  constructor
  · intro u v
    simp only [dual,LinearMap.comp_apply,(Q_proj s t).adjoint,(R_proj t).adjoint,← QR h]
  · intro v
    simp only [dual,LinearMap.comp_apply,← QR h,(Q_proj s t).square,(R_proj t).square]

omit [Fintype G] in
theorem RQ_cross (h : s ≠ i) (v : Wave n (Fin k) G) :
    Reverse.R i (Reverse.Q s j v) = Reverse.Q s j (Reverse.R i v) :=
  link_comm (by simp [half,h.symm]) (by simp [half,stored]) (by simp [target,half])
    (by simp [target,stored]) _

theorem dual_transfer (hi : s ≠ i) (hj : s ≠ j) (hne : i ≠ j)
    (v : Wave n (Fin k) G) :
    weight (dual k G s i (dual k G s j v)) =
      ((k : ℝ)⁻¹ ^ 2)^2 * weight (dual k G s j v) := by
  let z := dual k G s j v
  have hq : Reverse.Q s j z = z := (Q_proj s j).square _
  have hr : Reverse.R j z = z := by
    change Reverse.R j (Reverse.Q s j (Reverse.R j v)) = Reverse.Q s j (Reverse.R j v)
    rw [← QR hj,(R_proj j).square]
  have hq' : Reverse.Q s j (Reverse.R i z) = Reverse.R i z := by rw [← RQ_cross hi,hq]
  have hh : weight (Reverse.Q s i (Reverse.R i z)) = (k : ℝ)⁻¹ ^ 2 * weight (Reverse.R i z) := by
    simpa only [Fintype.card_fin] using link_transfer (k := stored i)
      (by simp [half,stored]) (by simp [half,stored])
      (by simp [stored,hne.symm]) hq'
  have hr' : link target (half j) z = z := by rw [link_symm (by simp [half,target])]; exact hr
  have ht : weight (Reverse.R i z) = (k : ℝ)⁻¹ ^ 2 * weight z := by
    change weight (link (half i) target z) = _
    rw [link_symm (by simp [half,target])]
    simpa only [Fintype.card_fin] using link_transfer (k := half i)
      (by simp [half,target]) (by simp [half,target])
      (by simp [half,hne.symm]) hr'
  change weight (Reverse.Q s i (Reverse.R i z)) = _
  rw [hh,ht,← mul_assoc,← sq]

theorem dual_bound [NeZero k] (s : Fin n) (B : Finset (Fin n)) (hs : s ∉ B)
    (hb : B.card ≤ k^2) (v : Wave n (Fin k) G) :
    ∑ t ∈ B, weight (Reverse.Q s t (Reverse.R t v)) ≤ 2 * weight v := by
  have he : ∀ t ∈ B, s ≠ t := fun t ht h => hs (h.symm ▸ ht)
  have h := packed_bound B (dual k G s) v (by positivity : 0 ≤ (k:ℝ)⁻¹^2)
    (fun t ht => dual_proj (he t ht))
    (fun i hi j hj hn => dual_transfer (he i hi) (he j hj) hn v)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _))
  have hk' : 0 < k := NeZero.pos k
  have hk : 0 < (k:ℝ)^2 := by positivity
  have hc : (B.card:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hb
  rw [inv_pow,← div_eq_mul_inv]
  linarith only [(div_le_one hk).mpr hc]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
