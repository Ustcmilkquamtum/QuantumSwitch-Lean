import Accuracy.Optimal.Shared.Signed.Bilinear
import Accuracy.Optimal.Shared.Signed.Billing
import Accuracy.Optimal.Shared.Signed.Net
import Accuracy.Optimal.Shared.Signed.Tune

/-!
# Signed directional transfer

The two direction nets have distinct roles. One supplies scalar
exponential tests for the random matrix. The other supplies one common
operator for every direction chosen from an arbitrary external record.
The operator is fixed before the decomposition of the tape density.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Moments Precision Gaussian

namespace Signed

variable {k q : ℕ} {s : Finset (Vec (Fin k))} (hs : TestNet s)
  {c d : Bit} {A t : ℝ} {ρ : CMatrix (Tape k q)}

theorem dir_unit (a : Axes k) (c : Bit) : ‖WithLp.toLp 2 (a.dir c)‖ = 1 := by
  have h : lengthSq (a.dir c) = 1 := a.unit c
  rw [lengthSq_norm] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (a.dir c))]

theorem common_bound (q : ℕ) (hk : 1 ≤ (k:ℝ)) (h : c ≠ d)
    (ht : 0 < t) (ht' : t^2 < 1) {r : ℝ} (hr : 1 ≤ r) (a : Axes k) :
    (signedMark q a c d)ᴴ * signedMark q a c d ≤
      ((16:ℝ) • CFC.sqrt (budget hs q c d t r)) ⊗ₖ (1 : CMatrix (Fin k)) := by
  rw [Matrix.smul_kronecker,← bilinear_eq]
  refine net_order hs (bilinear q c d)
    (((CFC.sqrt_nonneg _).posSemidef.kronecker Matrix.PosSemidef.one).nonneg)
      ?_ _ _ (dir_unit a c) (dir_unit a d)
  intro v w
  rw [bilinear_net q hs h]
  exact net_bound hs q hk h ht ht' hr (v,w)

theorem common_price (hn : s.card ≤ 9^(2*k)) (hρ : ρ.trace.re ≤ 1)
    (hm : SignedMoment ρ A t) (hA : 1 ≤ A) (h : c ≠ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hl : load q k*t^2 ≤ k) (hts : t^2 < 1)
    {Z : Type} [Fintype Z] {σ : Z → CMatrix (Tape k q)} (hσ : ∑ z, σ z ≤ ρ) :
    let P := (16:ℝ) • CFC.sqrt (budget hs q c d t (A+80))
    ∑ z, (σ z * (Pᴴ * P)).trace.re ≤ 768 * scale (A+80) t := by
  intro P
  refine (sum_price (Matrix.posSemidef_conjTranspose_mul_self P).nonneg hσ).trans ?_
  unfold P
  rw [conjTranspose_smul,star_trivial,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,CFC.sqrt_mul_sqrt_self _
      (budget_nonneg hs q h hts _),price_smul,price_smul]
  linarith [budget_price hs hn hρ hm hA h ht ht' hl]

end Signed

open Signed

theorem signed_estimate : Precision.SignedEstimate := by
  intro A b hA hb hb'
  refine ⟨768 * (16*(A+80)/b)^4,by positivity,1,?_⟩
  intro k q _ hk hl ρ _ hρ hm Z _ σ _ hσ a c d h
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨s,hs,hn⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hn
  let t := b * Real.sqrt (k / (k + load q k))
  obtain ⟨ht,ht',hts,hlt,he⟩ := tune (zero_lt_one.trans_le hk') hl hb hb'
  refine ⟨fun _ => (16:ℝ) • CFC.sqrt (budget hs q c d t (A+80)),
    fun z => common_bound hs q hk' h ht hts (by linarith) (a z),?_,?_⟩
  · intro z
    rw [conjTranspose_smul,star_trivial,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
  refine (common_price hs hn hρ hm hA h ht.le ht' hlt hts hσ).trans_eq ?_
  rw [he,mul_assoc]

end QuantumSwitch.Accuracy.Optimal.Shared
