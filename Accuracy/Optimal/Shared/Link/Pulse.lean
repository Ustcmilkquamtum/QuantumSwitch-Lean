import Accuracy.Optimal.Shared.Link.Tag
import Accuracy.Optimal.Shared.Link.Coefficients

/-! # The selected tag is the matrix of right derivatives on its Haar coordinate -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision Precision.World Precision.Film

variable {k K : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  [NeZero k] (x : Wave k K X) (c d : Bit) (G : Geometry k) (O : Angles k K)
  (M : Matrix (Fin k × Y) (WireOut k K × X) ℂ)
  (a : Tag K) (w : World k K) (V : Basis k)

omit [NeZero k] in
theorem expand_coeff (i j : Fin k) (F : Data k → Data k → ℂ) :
    (∑ r, ∑ s, coeffs G O a c d i j r s * F r s) =
      ∑ p : Pair k, energy G O c d (i,j) a p.1 p.2 * F (c,p.1) (d,p.2) := by
  simp only [coeffs,Fintype.sum_prod_type,Matrix.of_apply,ite_and,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [DecidableEq Y] in
theorem pulse_eq (p : Pair k) (j : Fin k) (y : Y) :
    act M (x.pulse (T a) c d p) (update w (T a) V) (j,y) =
      Haar.D (c,p.1) (d,p.2) (fun W => act M x.field (update w (T a) W) (j,y)) V :=
  (congrFun ((((x.law (T a) c d p).act M (j,y)).localD w).deriv) V).symm

theorem tagged_derivative :
    tagged x c d G O M a (update w (T a) V) =
      fun p : Fin k × Y => ∑ j, ∑ r, ∑ s, coeffs G O a c d p.1 j r s *
        Haar.D r s (fun W => act M x.field (update w (T a) W) (j,p.2)) V := by
  funext p
  rcases p with ⟨i,y⟩
  rw [tagged_at]
  apply Finset.sum_congr rfl
  intro j _
  rw [expand_coeff]
  exact Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (pulse_eq x c d M a w V r j y)

end QuantumSwitch.Accuracy.Optimal.Shared.Link
