import Accuracy.Optimal.Sectors.Cost
import Accuracy.Optimal.Sectors.Spectral
import Accuracy.Optimal.Moments.Initialize

/-! # Uniform quadratic moments and the two polynomial tails -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

/-- False denotes C on the tape, true denotes D on the Haar coefficients. -/
def scale (k : ℕ) (T : ℝ) (b : Bool) :=
  if b then (k:ℝ)^3*T else (k:ℝ)^2*T

def growth (A : ℝ) := 256*(exponent A+100)^2*3^2

def constant (A : ℝ) := 16*A*growth A^2

def quadratic (C : Couple k H) (X : Register) (b : Bool) (c e : Bit) : CMatrix (X × H) :=
  liftOp X (square (C.side b) c e)

variable [NeZero k] {C : Couple k H} {v : X × H → ℂ}

theorem rate_exact (k : ℕ) [NeZero k] (A : ℝ) : rate k (2*k) (exponent A) = growth A := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [rate,growth,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hk]
  norm_num

omit [NeZero k] in
theorem price_exact (ha : 1 ≤ A) (ht : 1 ≤ T) (b : Bool) :
    fee k b (width A T) * growth A^2 = constant A * scale k T b := by
  rw [fee,mul_pow,width_sq ha ht,constant,scale]
  cases b <;> simp <;> ring

theorem quadratic_moment (ha : 1 ≤ A) (ht : 1 ≤ T)
    (P : Probes k (C.alphabet (width_ge ha ht)))
    (hp : P.test = C.checks (width A T))
    (h : Ready C (width A T) (exponent A) v) (b : Bool) {c e : Bit} (hne : c ≠ e) :
    mag ((quadratic C X b c e)^k *ᵥ v) ≤ (constant A * scale k T b)^k := by
  have he : Real.exp (-(k:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hd := P.lengths (exponent_nn ha) (by rw [hp]; exact h.initial)
    h.norm he (by norm_num) (2*k)
  have hg := hd.apply (power_cost (square_cost C (width_ge ha ht) X b hne) k)
  rw [rate_exact,mul_one,pow_mul,← mul_pow,price_exact ha ht] at hg
  exact hg

theorem quadratic_tail {u : Axes k} {w : Packed L k n X}
    (ha : 1 ≤ A) (ht : 1 ≤ T) (ht' : 0 < t)
    (h : Ready (mix u L n) (width A T) (exponent A) w) (b : Bool) {c e : Bit}
    (hne : c ≠ e) :
    weight (high (quadratic (mix u L n) X b c e) (t * scale k T b) *ᵥ w) ≤
      (constant A / t)^k := by
  have hs : 0 < scale k T b := by
    have ht₀ := zero_lt_one.trans_le ht
    have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
    unfold scale
    split <;> positivity
  apply high_tail (square_lift _ _ _ _) ht' hs h.norm
  exact quadratic_moment ha ht (u.jointProbes n _ _ (L.law _)) rfl h b hne

theorem quadratic_both {u : Axes k} {w : Packed L k n X}
    (ha : 1 ≤ A) (ht : 1 ≤ T) (ht' : 0 < t)
    (h : Ready (mix u L n) (width A T) (exponent A) w) (b : Bool) {c e : Bit}
    (hne : c ≠ e) :
    let f a d := weight (high (quadratic (mix u L n) X b a d) (t * scale k T b) *ᵥ w)
    f c e + f e c ≤ (2 * constant A / t)^k := by
  intro f
  have ha' := zero_le_one.trans ha
  have hm : 0 ≤ constant A := by unfold constant; positivity
  refine (add_le_add (quadratic_tail ha ht ht' h b hne)
    (quadratic_tail ha ht ht' h b hne.symm)).trans ?_
  rw [← two_mul,mul_div_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (NeZero.ne k)) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Sectors
