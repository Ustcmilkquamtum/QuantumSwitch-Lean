import QuantumSwitch.Haar.Dual.FormalShapes

/-!
# Uniqueness in the polynomial ring

The positive Haar weights rule out a nonzero homogeneous polynomial
of zero mass. Equality of projected functions therefore determines
all formal coefficients, including the derivatives before evaluation.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype K]
  {n : ℕ} (ι : K ↪ T)

theorem formal_zero (hn : n ≤ Fintype.card T) {p : Poly T K} (hp : p.IsHomogeneous n)
    (h : mass (evaluate ι p) = 0) : p = 0 := by
  obtain ⟨M,hM,hc,rfl⟩ := formal_tensor ι hp
  rw [form_eval ι hM] at h
  rw [symmetric_zero hn hc h]
  simp [form]

theorem formal_unique (hn : n ≤ Fintype.card T) {p q : Poly T K}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (h : mass (evaluate ι (p - q)) = 0) : p = q := by
  apply sub_eq_zero.mp
  refine formal_zero ι hn ?_ h
  exact (MvPolynomial.homogeneousSubmodule (T × K) ℂ n).sub_mem hp hq

theorem formal_shape_unique [DecidableEq K] (hn : n ≤ Fintype.card T)
    {μ : YoungDiagram} (hμ : μ ∈ shapes n) {f : Func T} {p q : Poly T K}
    (hp : ProjectsShape ι n μ f p) (hq : ProjectsShape ι n μ f q) : p = q :=
  formal_unique ι hn (level_homogeneous (shape_le_level hμ hp.1))
    (level_homogeneous (shape_le_level hμ hq.1)) (projection_unique ι hp hq)

end QuantumSwitch.Haar.Dual
