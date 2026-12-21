import Accuracy.Optimal.Sectors.BoxGram

/-! # A per-call norm price from the two block traces -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K : ℕ}
namespace Second

variable (F : Frames k K) (g : CMatrix (Data k))

variable [NeZero k] [NeZero K] {b : ℝ}

omit [NeZero K] in
theorem core_le (hb : 0 ≤ b) (hm : ∀ c, mass g c ≤ k+2*k*b) :
    pull (core F g) (core F g) ≤ (1+b) • (1 : CMatrix (Code k K)) := by
  let δ := fun u : Code k K => (1+b) -
    if u.2.1 = 0 then 1 else (1+(k:ℝ)⁻¹ * mass g u.2.2.1)/2
  have hd (u : Code k K) : 0 ≤ δ u := by
    unfold δ
    split
    · linarith
    have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
    have he := (inv_mul_le_iff₀ hk).mpr (show mass g u.2.2.1 ≤ (k:ℝ)*(1+2*b) by
      linarith only [hm u.2.2.1])
    linarith only [he]
  have he : (1+b) • (1 : CMatrix (Code k K)) - pull (core F g) (core F g) =
      Matrix.diagonal (fun u => ((δ u):ℂ)) := by
    ext u v
    simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,Matrix.one_apply,
      pull,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      show ∀ z : ℂ, star z = conj z from fun _ => rfl,core_trace,Matrix.diagonal_apply]
    by_cases h : u = v
    · subst v
      by_cases hr : u.2.1 = 0 <;> simp [δ,hr]
    simp [h]
  rw [Matrix.le_iff,he]
  exact Matrix.posSemidef_diagonal_iff.mpr fun u => Complex.zero_le_real.mpr (hd u)

theorem box_le (hb : 0 ≤ b) (hm : ∀ c, mass g c ≤ k+2*k*b) :
    innerStep (T := Device k K) (box F g) (box F g) ≤ (1+b) • (1 : CMatrix (Port k K)) := by
  rw [box,install_pull,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have he := Finset.sum_le_sum (s := Finset.univ) fun f _ =>
    Iso.back_mono (retract (k := k) (K := K) f) (core_le F g hb hm)
  unfold Iso.back at he
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,← Finset.smul_sum,retract_iso]
    using he

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
