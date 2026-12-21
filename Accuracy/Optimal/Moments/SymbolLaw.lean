import Accuracy.Optimal.Moments.GramMat
import Accuracy.Optimal.Moments.Tracked

/-! # Differentiable density of the collective measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

structure SymbolLaw (C : Couple k H) (M : CMatrix (Data k) → CMatrix H) : Prop where
  poly : PolyK M
  exactMean : MeanK M = 1
  deriv : ∀ (i j : Data k) K, Tangent (fun z => M (flowAt i j K z)) (M K * (C.side true).unit i j)
  adj : ∀ x, (M (collectiveK x))ᴴ = M (collectiveK x)
  comm : ∀ K i j, Commute (M K) ((C.side false).unit i j)

namespace Layers

variable (L : Layers) {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
theorem algebraic_action : PolyK (T := T) (L.action (T := T)) := by
  rintro ⟨i,v⟩ ⟨j,w⟩
  by_cases h : i = j
  · subst j
    simp only [action,diag_same]
    exact Algebraic.power_entry _ _
  simp only [action,L.diag_ne _ h]
  exact Algebraic.const _

def density (K : CMatrix T) := L.measureRoot T * L.action K * L.measureRoot T

theorem density_change (K B : CMatrix T) : L.density (K*B) = L.density K * L.action B := by
  rw [density,density,← action_mul,Matrix.mul_assoc _ (L.measureRoot T) (L.action B),
    (L.measureRoot_commute B).eq,← Matrix.mul_assoc _ (L.action B),Matrix.mul_assoc _ _ (L.action B)]

theorem density_diff (i j : T) (K : CMatrix T) :
    Tangent (fun z => L.density (flowAt i j K z)) (L.density K * (L.rep T).unit i j) := by
  simp only [flowAt,L.density_change]
  exact ((L.rep T).deriv (Matrix.single i j 1)).left (L.density K)

end Layers

def gauge (L : Layers) (k n : ℕ) (K : CMatrix (Data k)) : CMatrix (Cloud L k n) :=
  L.density K ⊗ₖ (1 : CMatrix (Tape k n))

theorem gauge_eq (L : Layers) (x : Sample k) :
    gauge L k n (collectiveK x) = L.measureEffect x ⊗ₖ (1 : CMatrix (Tape k n)) := by
  rw [gauge,Layers.measureEffect_raw]
  rfl

theorem gauge_law (u : Axes k) (L : Layers) (n : ℕ) :
    SymbolLaw (mix u L n) (gauge L k n) where
  poly := ((PolyK.const _ |>.mul L.algebraic_action).mul (PolyK.const _)).kron (PolyK.const _)
  exactMean := by
    rw [MeanK,show gauge L k n ∘ collectiveK = _ from funext (gauge_eq (n := n) L)]
    exact ((L.law (Data k)).right (Tape k n)).total.2
  deriv i j K := by
    have he := (L.density_diff i j K).tensor_right (Tape k n)
    change Tangent _ (_ * ((L.rep (Data k)).unit i j ⊗ₖ (1 : CMatrix (Tape k n))))
    rw [gauge,← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact he
  adj x := by
    rw [gauge_eq]
    exact ((L.law (Data k)).right (Tape k n)).pos x |>.isHermitian.eq
  comm K i j := separated (L.density K) ((u.rep n).unit i j)

end QuantumSwitch.Accuracy.Optimal.Moments
