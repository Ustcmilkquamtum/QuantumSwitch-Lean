import QuantumSwitch.Haar.Dual.ContentComparison
import QuantumSwitch.Haar.Dual.PermutationGram
import QuantumSwitch.Haar.Dual.Uniqueness
import Verification.Audit

/-!
# Formal selection and the two derivations of the content correction

P.S3.6, qh-adjoint. Accuracy note, Haar lemma, one-box formula.
-/

open QuantumSwitch QuantumSwitch.Haar QIT Matrix MvPolynomial
open scoped ComplexConjugate

noncomputable section

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K]
  {n : ℕ} {μ ν : YoungDiagram} (ι : K ↪ T)

example (T : Type) [Fintype T] [DecidableEq T] (g h : Equiv.Perm (Fin n)) :
    Dual.permGram T n g h = (Fintype.card T : ℂ) ^ Gaussian.cycles (g⁻¹ * h) :=
  Dual.permGram_apply T g h

example (hn : n ≤ Fintype.card T) : IsUnit (Dual.permGram T n) :=
  Dual.permGram_unit hn

example (hn : n ≤ Fintype.card T) (M : CMatrix (Words n T)) :
    Yoshida.mean M = Dual.synthesize T
      ((Dual.permGram T n)⁻¹ *ᵥ fun g => ((Young.wires T n g)ᴴ * M).trace) :=
  Dual.mean_by_gram hn M

example {q : Poly T K} (hq : q.IsHomogeneous n) :
    ∃ M : CMatrix (Words n T), Dual.Columns ι M ∧ Dual.Symmetric M ∧ Dual.form ι M = q :=
  Dual.formal_tensor ι hq

example (hn : n ≤ Fintype.card T) {p q : Poly T K}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous n)
    (h : mass (evaluate ι (p - q)) = 0) : p = q :=
  Dual.formal_unique ι hn hp hq h

example (hn : n ≤ Fintype.card T) (hμ : μ ∈ Young.shapes n)
    {f : Frame T → ℂ} {p q : Poly T K}
    (hp : ProjectsShape ι n μ f p) (hq : ProjectsShape ι n μ f q) : p = q :=
  Dual.formal_shape_unique ι hn hμ hp hq

example {M : CMatrix (Words (n+1) T)} (hc : Dual.Symmetric M) (a : T) (u : K) :
    Dual.form ι (Dual.pick M a (ι u)) =
      ((n : ℂ) + 1)⁻¹ • pderiv (a,u) (Dual.form ι M) :=
  Dual.pick_derivative ι hc a u

example {M : CMatrix (Words (n+1) T)} (hc : Dual.Symmetric M)
    (N : CMatrix (Words n T)) (a b : T) :
    (Mᴴ * Dual.average (Dual.adjoin N a b)).trace =
      ((n : ℂ) + 1)⁻¹ * (((((n : ℂ) + 1) • Dual.pick M a b)ᴴ) * N).trace :=
  Dual.frobenius_adjoint hc N a b

example (a : T) (u : K) (hn : n < Fintype.card T) (hμ : μ ∈ Young.shapes n)
    (hν : ν ∈ Young.shapes (n+1)) {q : Poly T K}
    (hq : q ∈ shape T K (n+1) ν) (hb : Young.Branch μ ν) :
    ((Fintype.card T : ℂ) + Young.total ν - Young.total μ ≠ 0) ∧
    ∃ r, ProjectsShape ι n μ (evaluate ι (pderiv (a,u) q)) r ∧
      ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι q U)
        (((Fintype.card T : ℂ) + Young.total ν - Young.total μ)⁻¹ • r) :=
  Dual.direct_content ι a u hn hμ hν hq hb

example (a : T) (u : K) (hn : n < Fintype.card T) (hμ : μ ∈ Young.shapes n)
    (hν : ν ∈ Young.shapes (n+1)) {q : Poly T K}
    (hq : q ∈ shape T K (n+1) ν) (hb : ¬Young.Branch μ ν) :
    ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι q U) 0 ∧
      ProjectsShape ι n μ (evaluate ι (pderiv (a,u) q)) 0 :=
  Dual.direct_zero ι a u hn hμ hν hq hb

example (hn : n < Fintype.card T) (hμ : μ ∈ Young.shapes n)
    (hν : ν ∈ Young.shapes (n+1)) {p q : Poly T K} (hp : p ∈ shape T K n μ)
    (hq : q ∈ shape T K (n+1) ν) (hb : Young.Branch μ ν) (a : T) (u : K) :
    pairing (evaluate ι p) (fun U => conj (U.val a (ι u)) * evaluate ι q U) =
      pairing (evaluate ι p) (evaluate ι (pderiv (a,u) q)) /
        ((Fintype.card T : ℂ) + Young.total ν - Young.total μ) :=
  Dual.qh_adjoint ι hn hμ hν hp hq hb a u

run_cmd do
  for n in [``Dual.permGram_trace, ``Dual.wires_trace, ``Dual.permGram_apply, ``Dual.read_coefficients,
      ``Dual.cycle_synthesize, ``Dual.permGram_unit, ``Dual.mean_by_gram,
      ``Dual.form_eval, ``Dual.symmetric_apply, ``Dual.form_average, ``Dual.formal_tensor,
      ``Dual.formal_zero, ``Dual.formal_unique, ``Dual.formal_shape_unique,
      ``Dual.pick_columns, ``Dual.derivative_mon, ``Dual.marked_move, ``Dual.marked_last,
      ``Dual.derivative_form, ``Dual.shapeCoeff_coeff, ``Dual.form_shapes, ``Dual.form_projects,
      ``Dual.shape_support, ``Dual.shape_tensor, ``Dual.attach_coeff, ``Dual.attach_selected,
      ``Dual.attach_equivariant, ``Dual.attach_sector, ``Dual.remove_last, ``Dual.attach_last,
      ``Dual.remove_attach, ``Dual.pick_zero, ``Dual.level_content, ``Dual.branch_content,
      ``Dual.derivative_projects, ``Dual.entry_projects, ``Dual.direct_content, ``Dual.direct_zero,
      ``Dual.adjoin_columns, ``Dual.adjoin_form, ``Dual.multiply_form, ``Dual.average_frob,
      ``Dual.adjoin_frob, ``Dual.frobenius_adjoint, ``Dual.inner_left, ``Dual.inner_right,
      ``Dual.weight_ratio, ``Dual.mul_inner, ``Dual.diff_inner, ``Dual.weighted_adjoint,
      ``Dual.pick_symmetric, ``Dual.pick_derivative, ``Dual.shape_unique, ``Dual.content_agreement,
      ``Dual.qh_adjoint] do
    Verification.checkTheorem n
