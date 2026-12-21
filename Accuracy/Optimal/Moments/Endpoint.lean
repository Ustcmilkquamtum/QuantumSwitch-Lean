import Accuracy.Optimal.Moments.Bracket
import Accuracy.Optimal.Moments.Magnitude

/-! # Bounding all intermediate powers by two endpoints -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem endpoint {u : ℕ → ℝ} (hp : ∀ i, 0 ≤ u i)
    (hc : ∀ i, u (i+1)^2 ≤ u i * u (i+2)) (hn : n ≤ m) :
    u n ≤ max (u 0) (u m) := by
  have up (i : ℕ) (hi : u i < u (i+1)) : u (i+1) < u (i+2) := by
    by_contra! h
    have h₀ : 0 < u (i+1) := lt_of_le_of_lt (hp i) hi
    have hh := mul_le_mul_of_nonneg_left h (hp i)
    nlinarith only [hh,hc i,mul_lt_mul_of_pos_right hi h₀]
  have persist (i l : ℕ) (hi : u i < u (i+1)) (hl : i+1 ≤ l) :
      u (i+1) ≤ u l ∧ u l < u (l+1) := by
    induction hl with
    | refl => exact ⟨le_rfl,up i hi⟩
    | step _ ih => exact ⟨ih.1.trans ih.2.le,up _ ih.2⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    rcases le_or_gt (u (n+1)) (u n) with h|h
    · exact h.trans (ih (by omega))
    exact (persist n m h hn).1.trans (le_max_right _ _)

def orbit (P : CMatrix H) (v : X × H → ℂ) (j : ℕ) := (liftOp X P)^j *ᵥ v

variable {A : Alphabet H} {P : CMatrix H} (v : X × H → ℂ)

@[simp] theorem orbit_zero (P : CMatrix H) (v : X × H → ℂ) : orbit P v 0 = v := by simp [orbit]

theorem orbit_succ (P : CMatrix H) (v : X × H → ℂ) (i : ℕ) :
    orbit P v (i+1) = liftOp X P *ᵥ orbit P v i := by
  rw [orbit,orbit,pow_succ',Matrix.mulVec_mulVec]

theorem Interference.endpoint (h : Interference A k P) (hn : n ≤ m) :
    mag (orbit P v n) ≤ max (mag v) (mag (orbit P v m)) := by
  have hc (i : ℕ) : mag (orbit P v (i+1))^2 ≤
      mag (orbit P v i) * mag (orbit P v (i+2)) := by
    have he := mag_adjoint (orbit P v i) (liftOp X P)
    rw [lift_adj,h.symm,← orbit_succ,← orbit_succ] at he
    exact he
  simpa only [orbit_zero] using Moments.endpoint (fun i => mag_nn (orbit P v i)) hc hn

def reserve (P : CMatrix H) (v : X × H → ℂ) (m k : ℕ) :=
  mag v + mag (orbit P v m) + Real.exp (-(k:ℝ))

theorem reserve_nn (P : CMatrix H) (v : X × H → ℂ) (m k : ℕ) : 0 ≤ reserve P v m k :=
  add_nonneg (add_nonneg (mag_nn _) (mag_nn _)) (Real.exp_pos _).le

theorem Interference.orbit_bound (h : Interference A k P) (hn : n ≤ m) :
    mag (orbit P v n) ≤ Moments.reserve P v m k := by
  apply (h.endpoint v hn).trans
  unfold Moments.reserve
  have he := Real.exp_pos (-(k:ℝ))
  exact max_le (by linarith [mag_nn (orbit P v m)]) (by linarith [mag_nn v])

end QuantumSwitch.Accuracy.Optimal.Moments
