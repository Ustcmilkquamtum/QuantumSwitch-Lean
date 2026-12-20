import Accuracy.TwoSidedCorrection.Parameters
import Accuracy.TwoSidedCorrection.PortResource

/-!
# All the identities of the two-sided port lemma for one resource

The downstream circuit uses only diagonal fourth moments and the
existence of a commuting rotation. Here the full sender expectation and
the specific tensor power of the conjugate unitary appear explicitly.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Auxiliary Tracial Ports
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T σ : Type} [Fintype T] [DecidableEq T] [Fintype σ] [DecidableEq σ]

def senderMean (ρ : Matrix σ σ ℂ) (A : Matrix (T × σ) (T × σ) ℂ) :=
  meanBlocks ρ (block A)

omit [Fintype T] [DecidableEq T] [DecidableEq σ] in
theorem senderMean_add (ρ : Matrix σ σ ℂ) (A B : Matrix (T × σ) (T × σ) ℂ) :
    senderMean ρ (A+B) = senderMean ρ A + senderMean ρ B := by
  ext i j
  change (ρ * (block A i j + block B i j)).trace = _ + _
  rw [Matrix.mul_add, Matrix.trace_add]
  rfl

omit [Fintype T] in
theorem senderMean_one {ρ : Matrix σ σ ℂ} (hρ : ρ.trace = 1) :
    senderMean (T := T) ρ 1 = 1 := by
  have h (i j : T) : block (1 : Matrix (T × σ) (T × σ) ℂ) i j =
      (1 : Matrix T T ℂ) i j • (1 : Matrix σ σ ℂ) := by
    rw [← Matrix.one_kronecker_one (m := T) (n := σ)]
    rfl
  ext i j
  simp only [senderMean, meanBlocks, Matrix.of_apply, h, tau, Matrix.mul_smul,
    Matrix.trace_smul, hρ, smul_eq_mul, mul_one]

namespace Ports.Readout

variable {n : ℕ} {t C : ℝ} (p : Readout T n t C)

theorem second :
    senderMean (p.χ * p.χᴴ) (p.H ^ 2) = (2 * p.h : ℂ) • (1 : Matrix T T ℂ) := by
  rw [pow_two, ← show flatten (square (block p.H)) = p.H * p.H from flatten_square _]
  exact p.moments.second

theorem unit_square : senderMean (p.χ * p.χᴴ) ((1+p.H) ^ 2) = 1 := by
  have hsum : (1+p.H) ^ 2 = 1 + p.H + p.H + p.H ^ 2 := by
    simp only [pow_two, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, add_assoc]
  have hfirst : senderMean (p.χ * p.χᴴ) p.H = (-p.h : ℂ) • (1 : Matrix T T ℂ) :=
    p.moments.first
  rw [hsum, senderMean_add, senderMean_add, senderMean_add, senderMean_one p.moments.normalized,
    hfirst, p.second, mul_smul, two_smul, neg_smul]
  abel

theorem size :
    p.h ≤ (8192*C^2)^2 * t^2 ∧ p.μ ≤ (8192*C^2)^2 * t^4 := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) p.rate.single 2
  have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) p.rate.double 2
  rw [Real.sq_sqrt (by linarith [p.moments.h_nonneg]), mul_pow] at hs
  rw [Real.sq_sqrt (by linarith [p.moments.μ_nonneg]), mul_pow, ← pow_mul] at hd
  exact ⟨le_trans (by linarith [p.moments.h_nonneg]) hs,
    le_trans (by linarith [p.moments.μ_nonneg]) hd⟩

/-- Equations (82) and (83), with a single isometry and both resources. -/
def Full : Prop :=
  let ρ := p.χ * p.χᴴ
  ρ.trace = 1 ∧ (p.η * p.ηᴴ).trace = 1 ∧ p.Fᴴ * p.F = 1 ∧
  ‖applyTo p.χ (p.F * (1+p.H)) - encoding p.η‖ ≤ 8*C^3*t^3 ∧
  p.Hᴴ = p.H ∧ ‖p.H‖ ≤ 4 ∧
  senderMean ρ ((1+p.H)^2) = 1 ∧
  senderMean ρ p.H = (-p.h : ℂ) • (1 : Matrix T T ℂ) ∧
  senderMean ρ (p.H^2) = (2*p.h : ℂ) • (1 : Matrix T T ℂ) ∧
  senderMean ρ (p.H^4) = (p.μ : ℂ) • (1 : Matrix T T ℂ) ∧
  0 ≤ p.h ∧ p.h ≤ (8192*C^2)^2*t^2 ∧ 0 ≤ p.μ ∧ p.μ ≤ (8192*C^2)^2*t^4 ∧
  Commute ((1 : Matrix T T ℂ) ⊗ₖ ρ) p.H ∧
  ∀ U : Matrix T T ℂ, Uᴴ * U = 1 →
    Commute ρ (rotate U (n+1)) ∧ Commute p.H (U ⊗ₖ rotate U (n+1))

end Ports.Readout

/-- Draft 2, Lemma S4.2. Both constants and the large-L threshold are absolute. -/
theorem port_witness (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {L : ℕ} (hL : threshold ≤ L) :
    ∃ n : ℕ, n+1 ≤ (2 * Fintype.card T ^ 2 - Fintype.card T) * L ∧
      ∃ p : Readout T n (L : ℝ)⁻¹ profileScale, p.Full := by
  have h₀ := threshold_ge.trans hL
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 0 < (L : ℝ) := by linarith
  have h₁ : 4 * profileScale ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans hL)))
  have hs : profileScale * (L : ℝ)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  obtain ⟨n,hn,w,z,h⟩ := profile_choice (d := Fintype.card T) Fintype.card_pos h₀
  obtain ⟨p,hχ,hH,hμ⟩ := h.explicit_readout hs (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ hl) profileScale_ge_one rfl
  refine ⟨n,hn,p,p.moments.normalized,p.normalized,p.isometry,p.close,?_,p.moments.bounded,
    p.unit_square,p.moments.first,p.second,?_,p.moments.h_nonneg,p.size.1,p.moments.μ_nonneg,
    p.size.2,?_,?_⟩
  · rw [hH]
    exact h.family.system.extended_adj _ _
  · rw [hχ,hH,hμ]
    simp only [senderMean,correctedOp,functionOf,h.family.system.extended_pow]
    exact h.family.mean _ _
  · rw [hχ,hH]
    exact h.family.function_commutes _ _
  · intro U hu
    rw [hχ,hH]
    exact ⟨marginal_rotate U, function_rotate _ _ U hu⟩

open Program

/-- Draft 2, Lemma S4.4. One setup is chosen before the output register
and the isometry of the parallel channel. The readout obeys S4.2. -/
theorem port_amplitude (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {L : ℕ} (hL : threshold ≤ L) :
    ∃ k n : ℕ, ∃ s : Setup T k n L, s.read.Full ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
        (V : Matrix (T × E) T ℂ), Vᴴ * V = 1 →
        ‖fixedAmplitude n L s.read.χ (block s.read.H) V - V‖ ≤
          amplitudeCoefficient (8192 * profileScale ^ 2) * (L : ℝ)⁻¹ ^ 3 := by
  obtain ⟨k,hk,p,hp⟩ := port_witness T hL
  obtain ⟨_,n,⟨u⟩⟩ := threshold_setup T hL
  let s : Setup T k n L := ⟨p,u.positive,u.count,hk,u.small⟩
  refine ⟨k,n,s,hp,?_⟩
  intro E _ _ _ V hv
  exact fixedAmplitude_bound p.moments s.positive s.count p.rate s.small V hv

end

end QuantumSwitch.Accuracy.TwoSided
