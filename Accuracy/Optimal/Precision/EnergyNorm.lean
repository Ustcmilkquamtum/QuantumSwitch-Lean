import Accuracy.Optimal.Precision.ActiveNorm

/-!
# The metric derivative on B

The simultaneous coefficient matrix is a permitted rearrangement of
the rotated metric divided by k. This gives a small bound on the entire
last-slot row, in either orientation.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

def costs (G : Geometry k) (O : Angles k K) (c d : Bit) (a : Tag K) : CMatrix (Pair k) :=
  Matrix.of fun i p => energy G O c d p a i.1 i.2

theorem costs_forward (G : Geometry k) (O : Angles k K) (a : Tag K) :
    costs G O 0 1 a =
      (k:ℂ)⁻¹ • Prior.permute (Equiv.swap 1 2) (linkMetric G O a) := by
  ext ⟨x,y⟩ ⟨i,j⟩
  rw [costs,Matrix.of_apply,energy_forward]
  rfl

theorem costs_reverse (G : Geometry k) (O : Angles k K) (a : Tag K)
    (i p : Pair k) :
    costs G O 1 0 a i p = conj (costs G O 0 1 a i.swap p.swap) := by
  have he := energy_reverse G O p.swap a 0 1
  rw [Prod.swap_swap] at he
  rw [costs,Matrix.of_apply,he]
  rfl

theorem costs_bound {G : Geometry k} {O : Angles k K} {z : ℝ}
    (h : Prior.Allowed O z G) (a : Tag K) {c d : Bit} (hc : c ≠ d) :
    Bound ((z/k)^2) (costs G O c d a) := by
  have h0 : Bound ((z/k)^2) (costs G O 0 1 a) := by
    rw [costs_forward,div_eq_mul_inv,mul_pow,mul_comm]
    simpa only [norm_inv,Complex.norm_natCast] using!
      (h.all a (Equiv.swap 1 2)).scalar (k:ℂ)⁻¹
  rcases (show ∀ x y : Bit, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) by decide)
    c d hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h0
  · have hh := h0.conjugate.permute (Equiv.prodComm _ _) (Equiv.prodComm _ _)
    have he : costs G O 1 0 a =
        Matrix.of fun i p => conj (costs G O 0 1 a i.swap p.swap) := by
      ext i p
      exact costs_reverse _ _ _ _ _
    rw [he]
    exact hh

variable [NeZero k]

theorem costs_weaken {G : Geometry k} {O : Angles k K} {z : ℝ}
    (h : Prior.Allowed O z G) (a : Tag K) {c d : Bit} (hc : c ≠ d) :
    Bound (z^2) (costs G O c d a) := by
  refine (costs_bound h a hc).mono ?_
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos k)))

namespace World

variable [NeZero K]

variable {G : Geometry k} {O : Angles k K} (F : Frames k K) {c d : Bit}

theorem fixedB_bound {z : ℝ} (h : Prior.Allowed O z G) (hc : c ≠ d) :
    RowNorm ((Fintype.card (Tag K) : ℝ)^2 * ((k:ℝ)⁻¹*z^2))
      (fun i => Iso.expose (fixedB G O F c d i)) := by
  have hh := RowNorm.total _ (fun a =>
    (link_row F c d a).coeff (by positivity) (costs_weaken h a hc))
  refine Eq.mp ?_ hh
  congr 1
  funext i
  ext ⟨e,y⟩ x
  simp only [fixedB,dB_A,zero_add,Iso.expose,Matrix.of_apply,costs,Finset.sum_apply,
    Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply]

end World

end QuantumSwitch.Accuracy.Optimal.Precision
