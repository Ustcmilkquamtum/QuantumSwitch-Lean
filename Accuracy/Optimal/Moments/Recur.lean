import Accuracy.Optimal.Moments.MomentStep
import Accuracy.Optimal.Moments.WControl
import Accuracy.Optimal.Moments.Cap

/-! # One recursive bound for unequal left and right powers -/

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

def ValidDepth (C : Couple k H) (hl : 1 ≤ ℓ) (c e : Bit)
    (M : CMatrix (Data k) → CMatrix H) (p : ℕ) : Prop :=
  ∀ {m n l : ℕ}, m+n+l ≤ p → ∀ {X : Register} {E : CMatrix (Data k) → CMatrix X},
    Priced C hl c l M E →
    ∀ {A B : ℝ} {v w : X × H → ℂ},
      WordControl C hl c e p A v → WordControl C hl c e p B w →
      ‖overlap v (moment C c e m n M E *ᵥ w)‖ ≤ cap k ℓ m n l A B

theorem recur_right (h : SymbolLaw C M) (hne : c ≠ e) (hp : 2*(p+1) ≤ k)
    (ih : ValidDepth C hl c e M p) (h₀ : m+(n+1)+l ≤ p+1)
    (he : Priced C hl c l M E)
    (hv : WordControl C hl c e (p+1) A v) (hw : WordControl C hl c e (p+1) B w) :
    ‖overlap v (moment C c e m (n+1) M E *ᵥ w)‖ ≤ cap k ℓ m (n+1) l A B := by
  rw [moment_step h he.toDecoration hne,Matrix.add_mulVec,overlap_add_right,
    Matrix.smul_mulVec,overlap_smul_right,← Matrix.mulVec_mulVec,
    adjoint_pair ((C.side false).column X c e)ᴴ,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  refine (add_le_add ?_ (ih (m := m) (n := n) (l := l) (by omega) he
    (hv.shorten (by omega)) hw.go)).trans
    (cap_add hv.nonnegative hw.nonnegative (by exact_mod_cast (show 2*m ≤ k by omega)))
  by_cases h₁ : m = 0
  · simp [h₁]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  exact ih (m := m-1) (n := n) (l := l+1) (by omega) (he.next h (by omega))
    (hv.column hne) (hw.column hne)

end QuantumSwitch.Accuracy.Optimal.Moments
