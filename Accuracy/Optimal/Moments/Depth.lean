import Accuracy.Optimal.Moments.Recur

/-! # From the recursion to a scalar high moment at proportional order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b t : ℝ}

variable {C : Couple k H} {c e : Bit} {l : ℕ} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

variable {A B : ℝ} {v w : X × H → ℂ}

theorem bottom (he : Priced C hl c l M E) (h₀ : l ≤ p)
    (hv : WordControl C hl c e p A v) (hw : WordControl C hl c e p B w) :
    ‖overlap v (moment C c e 0 0 M E *ᵥ w)‖ ≤ cap k ℓ 0 0 l A B := by
  have hh := hw (j := 0) (by omega) (moment_zero e he)
  rw [orbit_zero,pow_zero,mul_one] at hh
  exact (mag_overlap _ _).trans ((mul_le_mul hv.norm hh (mag_nn _) hv.nonnegative).trans_eq
    (by unfold cap; ring))

theorem SymbolLaw.depth (h : SymbolLaw C M) (hl : 1 ≤ ℓ) (hne : c ≠ e) (hp : 2*p ≤ k) :
    ValidDepth C hl c e M p := by
  induction p with
  | zero =>
    intro m n l h₀ X E he A B v w hv hw
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    exact bottom he (by omega) hv hw
  | succ p ih =>
    intro m n l h₀ X E he A B v w hv hw
    have hi : ValidDepth C hl c e M p := ih (by omega)
    cases n with
    | succ n => exact recur_right h hne hp hi h₀ he hv hw
    | zero =>
      cases m with
      | zero => exact bottom he (by omega) hv hw
      | succ m =>
        rw [adjoint_pair,moment_adjoint _ _ _ _ h he.toDecoration,overlap_flip,
          Complex.norm_conj,cap_swap]
        exact recur_right h hne hp hi (by omega) he hw hv

theorem SymbolLaw.diagonal (h : SymbolLaw C M) (hne : c ≠ e)
    (hp : 4*m ≤ k) (hv : WordControl C hl c e (m+m) A v) :
    ‖overlap v (moment C c e m m M (fun _ => (1 : CMatrix X)) *ᵥ v)‖ ≤
      ((2*sizeScale k ℓ)^m*A)^2 := by
  refine (h.depth hl hne (by omega : 2*(m+m) ≤ k) (m := m) (n := m) (by omega : m+m+0 ≤ m+m)
    (h.simple hl c X) hv hv).trans_eq ?_
  unfold cap; ring

end QuantumSwitch.Accuracy.Optimal.Moments
