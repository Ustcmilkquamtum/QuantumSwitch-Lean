import Accuracy.Optimal.Moments.Affordable
import Accuracy.Optimal.Moments.Descend

/-! # Uniform pure product moments without a starting length assumption -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {v : X × H → ℂ} {w : ℝ}

theorem Pure.weaken (h : Pure A v p a) (hab : a ≤ b) : Pure A v p b := by
  constructor
  intro Y c R hR
  exact (h.apply hR).trans (mul_le_mul_of_nonneg_left hab hR.pos)

def shortRate (a : ℝ) := 1024*(a+100)^2

theorem short_ge (ha : 0 ≤ a) : 1 ≤ shortRate a := by
  have he := rate_ge 1 0 ha
  norm_num [rate] at he
  unfold shortRate
  linarith

theorem rate_short (_ha : 0 ≤ a) (hp : p ≤ k) [NeZero k] :
    rate k p a ≤ shortRate a := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hp' : (p:ℝ)/k ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hp)
  have h : (1+(p:ℝ)/k)^2 ≤ 2^2 := by gcongr; linarith
  unfold rate shortRate
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (a+100))]

namespace Probes

theorem lengths [NeZero k] (P : Probes k A)
    (ha : 0 ≤ a) (hi : Initially P.test v (Real.exp (a*k)))
    (hv : mag v ≤ w) (hw : Real.exp (-(k:ℝ)) ≤ w) (hu : w ≤ 2)
    (p : ℕ) : Pure A v p (rate k p a ^p*w) := by
  obtain ⟨M,hm,h⟩ := P.crude_pure
  have hw' := (mag_nn v).trans hv
  let N := ⌈M*k⌉₊
  have base (p : ℕ) (hp : N ≤ p) : Pure A v p (rate k p a ^p*w) :=
    (h v p w hv).weaken (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans hm) (rate_long ha hm hp) _) hw')
  have aux (d : ℕ) : ∀ p : ℕ, N ≤ p+d → Pure A v p (rate k p a ^p*w) := by
    induction d with
    | zero => exact fun p hp => base p (by omega)
    | succ d ih =>
      intro p hp
      by_cases hz : p = 0
      · subst p
        simpa only [pow_zero] using h v 0 w hv
      obtain ⟨j,hj,hd,he⟩ := affordable ha hw hu p
      exact P.down (Real.exp_pos _).le hi (ih (p+p) (by omega)) hv hj hd he
  exact aux N p (by omega)

theorem short [NeZero k] (P : Probes k A)
    (ha : 0 ≤ a) (hi : Initially P.test v (Real.exp (a*k))) (hv : mag v ≤ 1)
    (hp : p ≤ k) : Pure A v p (shortRate a ^p*(mag v+Real.exp (-(k:ℝ)))) := by
  have he : Real.exp (-(k:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hw := mag_nn v
  have h := P.lengths ha hi (le_add_of_nonneg_right (Real.exp_pos (-(k:ℝ))).le)
    (le_add_of_nonneg_left hw) (by linarith) p
  exact h.weaken (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (rate_ge _ _ ha)) (rate_short ha hp) _) (by positivity))

end Probes

end QuantumSwitch.Accuracy.Optimal.Moments
