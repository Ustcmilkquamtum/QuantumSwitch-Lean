import QuantumSwitch.Haar.ShapeProjection
import QuantumSwitch.Haar.VectorProjection
import Verification.Audit

/-! # Draft 2, S5, unnumbered Haar lemma including individual shape projections -/

open QuantumSwitch QuantumSwitch.Haar MvPolynomial
open scoped ComplexConjugate

example {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
    (ι : K ↪ E) {n : ℕ} (hn : n+1 < Fintype.card E)
    {μ ν : YoungDiagram} (hm : μ ∈ Young.shapes n) (hv : ν ∈ Young.shapes (n+1))
    (a : E) (i : K) {q : Poly E K} (hq : q ∈ shape E K (n+1) ν) :
    let f := fun V : Frame E => conj (V.val a (ι i)) * evaluate ι q V
    let g := evaluate ι (pderiv (a,i) q)
    (Young.Branch μ ν → ∃ r, ProjectsShape ι n μ g r ∧
      ProjectsShape ι n μ f (((Fintype.card E:ℂ) + Young.total ν - Young.total μ)⁻¹ • r)) ∧
    (¬Young.Branch μ ν → ProjectsShape ι n μ f 0 ∧ ProjectsShape ι n μ g 0) :=
  ⟨projections_content ι a i (by omega) hm hv hq,projections_zero ι a i hm hv hq⟩

run_cmd do
  for n in [``include_schur,``coefficients_mean,``mean_off_diagonal,
    ``split_shapes,``schur_ip_zero,``shape_orthogonal,
    ``multiply_shape,``projection_unique,``shape_projection,
    ``content_positive,``projections_zero,``projections_content,
    ``vector_projection] do
    Verification.checkTheorem n
