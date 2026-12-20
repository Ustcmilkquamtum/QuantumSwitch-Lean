import QuantumSwitch.Haar.Dual.Comparison
import QuantumSwitch.Haar.Dual.PieriProjection
import QuantumSwitch.Haar.Dual.Multiplicity
import Verification.Audit

/-!
# Negative-weight projection in P.S3.6 and A.S5

The dual proof uses the degree range in those two statements. Its
comparison to the energy proof is a separate dependency.
-/

open QuantumSwitch QuantumSwitch.Haar QIT Matrix
open scoped Classical ComplexConjugate

noncomputable section

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype K] [DecidableEq K]
  {n d : ℕ} {μ ν : YoungDiagram}

example (h : μ.colLen 0 ≤ d) :
    Young.alternant (fun i => Young.node μ i + if i = d then -1 else 0) (d+1) =
      Young.weylR (d+1) μ * Dual.factor d μ :=
  Dual.factor_dimension h

example (hT : Fintype.card T = d+1) (hn : n < Fintype.card T) (hν : ν.card = n) :
    (Dual.negative T n ν).trace =
      (Dual.factor d ν : ℂ) * (Young.weyl (Fintype.card T) ν : ℂ) * Young.specht ν :=
  Dual.dual_dimension hT hn hν

example (hn : n < Fintype.card T) (hμ : μ.card = n) (hb : Young.Branch μ ν) :
    (Dual.positive T n μ ν).trace =
      (Young.weyl (Fintype.card T) μ : ℂ) * Young.specht ν :=
  Dual.positive_dimension hn hμ hb

example (hn : n < Fintype.card T) :
    Dual.negative T (n+1) ν + ∑ μ ∈ (Young.shapes n).filter (fun μ => Young.Branch μ ν),
      Dual.positive T n μ ν = Dual.amp T (Young.schur T (n+1) ν) :=
  Dual.pieri_filter hn ν

example (hn : n < Fintype.card T) (U : Frame T) :
    conj U.val.trace * Dual.char (n+1) ν U = Dual.charMinus (n+1) ν U +
      ∑ μ ∈ (Young.shapes n).filter (fun μ => Young.Branch μ ν), Dual.char n μ U :=
  Dual.pieri_character hn ν U

example (hn : n < Fintype.card T) (hμ : μ.card = n) :
    pairing (Dual.char (T := T) n μ)
      (fun U => conj U.val.trace * Dual.char (n+1) ν U) =
      if Young.Branch μ ν then 1 else 0 :=
  Dual.positive_multiplicity hn hμ ν

example (hn : n+1 < Fintype.card T) (hμ : μ.card = n+1) :
    pairing (Dual.charMinus (T := T) (n+1) μ)
      (fun U => conj U.val.trace * Dual.char (n+1) ν U) =
      if μ = ν then 1 else 0 :=
  Dual.negative_multiplicity hn hμ ν

example (ι : K ↪ T) (hn : n < Fintype.card T) (M : CMatrix (Dual.Space T (n+1)))
    (hs : Dual.SelectedColumns ι M) (hc : Dual.Equivariant M) (hμ : μ.card = n) :
    ProjectsShape ι n μ
      (Dual.coeff (Dual.rho (n+1)) (Dual.amp T (Young.schur T (n+1) ν) * M))
      (Dual.branchPoly ι M μ ν) :=
  Dual.branch_projects ι hn hs hc hμ ν

example (ι : K ↪ T) (hk : Fintype.card K < Fintype.card T) (hn : n < Fintype.card T)
    {f : K → T → Poly T K} (hf : ∀ i a, (f i a).IsHomogeneous n) :
    ∃ q : Poly T K, Dual.DegreeProjection ι n (contraction ι f) q ∧
      mass (contraction ι f - evaluate ι q) ≤ ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
        ∑ i, ∑ a, mass (evaluate ι (f i a)) :=
  Dual.residual_bound ι hk hn hf

example (ι : K ↪ T) {A : Type} [Fintype A]
    (hk : Fintype.card K < Fintype.card T) (hn : n < Fintype.card T)
    {f : A → K → T → Poly T K} (hf : ∀ z i a, (f z i a).IsHomogeneous n) :
    ∃ q : A → Poly T K, (∀ z, Dual.DegreeProjection ι n (contraction ι (f z)) (q z)) ∧
      ∑ z, mass (contraction ι (f z) - evaluate ι (q z)) ≤
        ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
          ∑ i, ∑ a, ∑ z, mass (evaluate ι (f z i a)) :=
  Dual.vector_residual_bound ι hk hn hf

run_cmd do
  for n in [``Dual.factor_dimension, ``Dual.factor_ge, ``Dual.fixed_coefficient, ``Dual.cycle_mean,
      ``Dual.cycle_step, ``Dual.cycle_scalar, ``Dual.gram_factor, ``Dual.inverse_left,
      ``Dual.inverse_right, ``Dual.close_inverse, ``Dual.fixed_scalar, ``Dual.flip_shift,
      ``Dual.Q_insert, ``Dual.Q_idem, ``Dual.compressed_inverse, ``Dual.mixed_compression,
      ``Dual.rho_arm, ``Dual.Q_rho, ``Dual.mixed_integral, ``Dual.dual_dimension,
      ``Dual.kernel_scalar, ``Dual.ordinary, ``Dual.dual, ``Dual.ordinary_pair, ``Dual.mixed_pair,
      ``Dual.ordinary_inner, ``Dual.ordinary_mass, ``Dual.dual_inner, ``Dual.dual_mass,
      ``Dual.hs_compress, ``Dual.symmetric_tensor, ``Dual.stack_hs, ``Dual.stack_height,
      ``Dual.stack_coeff, ``Dual.lower_split, ``Dual.holomorphic, ``Dual.orthogonal,
      ``Dual.projects, ``Dual.projection_formula, ``Dual.residual_bound,
      ``Dual.vector_residual_bound, ``Dual.negative_star, ``Dual.negative_idem,
      ``Dual.negative_cross, ``Dual.negative_commute, ``Dual.positive_star, ``Dual.positive_idem,
      ``Dual.positive_zero, ``Dual.positive_cross, ``Dual.positive_negative,
      ``Dual.positive_commute, ``Dual.positive_sum, ``Dual.pieri_sum, ``Dual.negative_vacuum,
      ``Dual.pieri_filter, ``Dual.arm_character, ``Dual.positive_trace, ``Dual.positive_dimension,
      ``Dual.charBranch_eq, ``Dual.charMinus_one, ``Dual.pieri_character, ``Dual.pieri_vacuum,
      ``Dual.char_inner, ``Dual.charMinus_inner, ``Dual.charMinus_ordinary,
      ``Dual.positive_multiplicity, ``Dual.negative_multiplicity, ``Dual.vacuum_multiplicity,
      ``Dual.shapeCoeff_eval, ``Dual.branchPoly_mem, ``Dual.branchPoly_eval,
      ``Dual.branchPoly_zero, ``Dual.parent_split, ``Dual.negative_test, ``Dual.branch_projects,
      ``Dual.polynomial_zero, ``Dual.degree_unique, ``Dual.degree_projects, ``Dual.project_bound] do
    Verification.checkTheorem n
