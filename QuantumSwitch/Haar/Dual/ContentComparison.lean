import QuantumSwitch.Haar.Dual.Content
import QuantumSwitch.Haar.Dual.Weighted

/-!
# Matching the content formulas

The direct branch calculation and the Frobenius argument stand separately.
This file identifies the explicit representatives with the shape
projections from the differential proof, pointwise on every completion.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  {n : ℕ} (ι : K ↪ T) {μ ν : YoungDiagram}

theorem pick_symmetric {M : CMatrix (Words (n+1) T)} (h : Symmetric M) (a b : T) :
    Symmetric (pick M a b) := by
  intro g
  have he : wires T n g * pick M a b * (wires T n g)ᴴ = pick M a b := by
    ext x y
    have hi := symmetric_apply h (fixLast n g) (snoc a x) (snoc b y)
    rw [snoc_fix, snoc_fix] at hi
    rw [wires_conj]
    exact hi
  have hi := congrArg (· * wires T n g) he
  rw [Matrix.mul_assoc, wires_unitary, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at hi
  exact hi.symm

theorem pick_derivative {M : CMatrix (Words (n+1) T)} (hc : Symmetric M)
    (a : T) (u : K) :
    form ι (pick M a (ι u)) =
      ((n : ℂ) + 1)⁻¹ • MvPolynomial.pderiv (a,u) (form ι M) := by
  rw [derivative_form ι hc, inv_smul_smul₀ (by exact_mod_cast (Nat.succ_pos n).ne' :
    (n : ℂ) + 1 ≠ 0)]

variable [Nonempty T]

theorem shape_unique (hn : n ≤ Fintype.card T) (hμ : μ ∈ shapes n)
    {f : Func T} {p q : Poly T K}
    (hp : ProjectsShape ι n μ f p) (hq : ProjectsShape ι n μ f q) :
    evaluate ι p = evaluate ι q := by
  have hh := level_homogeneous
    (shape_le_level hμ ((shape T K n μ).sub_mem hp.1 hq.1))
  have hz := polynomial_zero ι hn hh (projection_unique ι hp hq)
  funext U
  have he := congrFun hz U
  simpa [evaluate,sub_eq_zero] using he

theorem content_agreement (a : T) (u : K) (hn : n < Fintype.card T)
    (hμ : μ ∈ shapes n) (hν : ν ∈ shapes (n+1)) (hb : Branch μ ν)
    {M : CMatrix (Words (n+1) T)} (h : Columns ι M) (hc : Symmetric M)
    (hq : form ι M ∈ shape T K (n+1) ν) :
    ∃ r, ProjectsShape ι n μ (evaluate ι (MvPolynomial.pderiv (a,u) (form ι M))) r ∧
      ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι (form ι M) U)
        (((Fintype.card T : ℂ) + total ν - total μ)⁻¹ • r) ∧
      evaluate ι r = evaluate ι (derivativePoly ι μ M a u) ∧
      evaluate ι (((Fintype.card T : ℂ) + total ν - total μ)⁻¹ • r) =
        evaluate ι (branchPoly ι (attach M a (ι u)) μ ν) := by
  obtain ⟨r,hr,hs⟩ := projections_content ι a u hn hμ hν hq hb
  have he := shape_support ι h hc hn (mem_shapes.mp hν) hq
  refine ⟨r,hr,hs,shape_unique ι hn.le hμ hr
    (derivative_projects ι h hc (mem_shapes.mp hμ) a u),?_⟩
  rw [branch_content ι hc he]
  exact shape_unique ι hn.le hμ hs (entry_projects ι hn h hc he (mem_shapes.mp hμ) a u)

theorem qh_adjoint (hn : n < Fintype.card T) (hμ : μ ∈ shapes n)
    (hν : ν ∈ shapes (n+1)) {p q : Poly T K} (hp : p ∈ shape T K n μ)
    (hq : q ∈ shape T K (n+1) ν) (hb : Branch μ ν) (a : T) (u : K) :
    pairing (evaluate ι p) (fun U => conj (U.val a (ι u)) * evaluate ι q U) =
      pairing (evaluate ι p) (evaluate ι (MvPolynomial.pderiv (a,u) q)) /
        ((Fintype.card T : ℂ) + total ν - total μ) := by
  rw [conjugate_ip]
  exact weighted_adjoint ι hn hμ hν hp hq hb a u

end QuantumSwitch.Haar.Dual
