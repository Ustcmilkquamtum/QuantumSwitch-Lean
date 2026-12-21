import Accuracy.Optimal.Shared.Mixed
import Accuracy.Lower.Frame.Coercive
import QuantumSwitch.Circuits.Basic

/-!
# Finite presentations for mixed polynomials

A presentation keeps the right generators on coefficient space before
quotienting out relations among the functions. Its dimension is free.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed
open Lower Lower.Frame

variable {E I T : Type} [Fintype E]

def block (h : I → I → CMatrix E) : CMatrix (I × E) :=
  Matrix.of fun p r => h p.1 r.1 p.2 r.2

def reverse (h : I → I → CMatrix E) : CMatrix (I × E) :=
  Matrix.of fun p r => h p.1 r.1 r.2 p.2

def stack (h : I → I → CMatrix E) (G : E → E → CMatrix T) : CMatrix (I × T) :=
  Matrix.of fun p r => ∑ a, ∑ b, h p.1 r.1 a b * G a b p.2 r.2

def Control (n : ℕ) (G : E → E → CMatrix T) [Fintype T] : Prop :=
  ∀ {I : Type} [Fintype I] (h : I → I → CMatrix E) {t : ℝ},
    0 ≤ t → Bound (t^2) (block h) → Bound (t^2) (reverse h) →
    Bound (((n:ℝ)*t)^2) (stack h G)

structure Chart (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (n : ℕ) where
  R : Register
  base : R → Haar.Frame E → ℂ
  gen : E → E → CMatrix R
  regular : ∀ x, Haar.Regular (base x)
  deriv : ∀ i j x V, Haar.D i j (base x) V = ∑ y, gen i j y x * base y V
  adj : ∀ i j, (gen i j)ᴴ = gen j i
  control : Control n gen

namespace Chart

variable [DecidableEq E] [Nonempty E] {n m : ℕ} (P : Chart E n)

def eval (v : P.R → ℂ) (V : Haar.Frame E) := ∑ x, v x * P.base x V

theorem eval_regular (v : P.R → ℂ) : Haar.Regular (P.eval v) :=
  Haar.Regular.sum _ fun _ _ => (Haar.Regular.const _).mul (P.regular _)

theorem eval_deriv (i j : E) (v : P.R → ℂ) : Haar.D i j (P.eval v) =
    P.eval (P.gen i j *ᵥ v) := by
  unfold eval
  rw [Haar.D_sum i j _ (fun x _ => (Haar.Regular.const (v x)).mul (P.regular x))]
  funext V
  simp only [Haar.D_mul i j (Haar.Regular.const _) (P.regular _),Haar.D_const,zero_mul,zero_add,
    P.deriv,Finset.mul_sum,Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def raise (h : n ≤ m) : Chart E m where
  R := P.R
  base := P.base
  gen := P.gen
  regular := P.regular
  deriv := P.deriv
  adj := P.adj
  control := by
    intro I _ H t ht hp hr
    exact (P.control H ht hp hr).mono (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht) _)

end Chart
end QuantumSwitch.Accuracy.Optimal.Shared.Mixed
