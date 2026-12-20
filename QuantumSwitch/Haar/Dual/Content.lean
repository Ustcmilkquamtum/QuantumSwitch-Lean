import QuantumSwitch.Haar.Dual.Entry

/-!
# The content denominator directly from the positive branch

Combining an index-pair selection with a normalized Bell contraction
contributes 1/D. Dividing by the Gram eigenvalue 1 + c/D leaves precisely
1/(D+c), where c is the box content. All differentiation is formal.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  {n : ℕ} (ι : K ↪ T) {μ ν : YoungDiagram}

def derivativePoly (μ : YoungDiagram) (M : CMatrix (Words (n+1) T)) (a : T) (u : K) :=
  ((n : ℂ) + 1) • shapeCoeff ι μ (pick M a (ι u))

theorem shapeCoeff_smul (μ : YoungDiagram) (M : CMatrix (Words n T)) (c : ℂ) :
    shapeCoeff ι μ (c • M) = conj c • shapeCoeff ι μ M := by
  unfold shapeCoeff
  rw [Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Complex.star_def]
  change monC x (schur K n μ *ᵥ (conj c • (fun z => (M * includeWord ι n)ᴴ z x))) = _
  rw [Matrix.mulVec_smul, map_smul]

theorem level_content {D : ℕ} (hd : 0 < D) (μ ν : YoungDiagram) :
    (D : ℂ) * (Bell.level D μ ν : ℂ) = (D : ℂ) + total ν - total μ := by
  have h : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold Bell.level
  push_cast
  field_simp
  ring

variable [Nonempty T]

theorem branch_content {M : CMatrix (Words (n+1) T)}
    (hc : Symmetric M) (hs : schur T (n+1) ν * M = M) (μ : YoungDiagram) (a : T) (u : K) :
    branchPoly ι (attach M a (ι u)) μ ν =
      ((Fintype.card T : ℂ) + total ν - total μ)⁻¹ • derivativePoly ι μ M a u := by
  simp only [branchPoly, remove_attach hc hs, shapeCoeff_smul, map_inv₀, map_natCast,
    sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add,
    Nat.cast_one, derivativePoly, smul_smul]
  rw [← level_content Fintype.card_pos, _root_.mul_inv_rev]
  congr 1
  ring

theorem derivative_projects {M : CMatrix (Words (n+1) T)}
    (h : Columns ι M) (hc : Symmetric M) (hμ : μ.card = n) (a : T) (u : K) :
    ProjectsShape ι n μ (evaluate ι (MvPolynomial.pderiv (a,u) (form ι M)))
      (derivativePoly ι μ M a u) := by
  rw [derivative_form ι hc]
  have he (q : Poly T K) (c : ℂ) :
      evaluate ι (c • q) = fun U => c * evaluate ι q U := by
    funext U
    simp [evaluate]
  rw [he]
  exact projects_scale ι (form_projects ι (pick_columns ι h a (ι u)) hμ) _

theorem entry_projects {M : CMatrix (Words (n+1) T)}
    (hn : n < Fintype.card T) (h : Columns ι M) (hc : Symmetric M)
    (hs : schur T (n+1) ν * M = M) (hμ : μ.card = n) (a : T) (u : K) :
    ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι (form ι M) U)
      (((Fintype.card T : ℂ) + total ν - total μ)⁻¹ • derivativePoly ι μ M a u) := by
  have h₁ := branch_projects ι hn (attach_selected ι h a (ι u))
    (attach_equivariant hc a (ι u)) hμ ν
  rwa [attach_sector hs, attach_coeff, ← form_eval ι h, branch_content ι hc hs] at h₁

theorem zero_projects {p : Poly T K} {f : Func T} (h : ProjectsShape ι n μ f p)
    (hz : evaluate ι p = 0) : ProjectsShape ι n μ f 0 := by
  refine ⟨Submodule.zero_mem _,?_⟩
  intro q hq
  rw [← h.2 q hq, Model.ip_zero]
  change 0 = pairing (evaluate ι q) (evaluate ι p)
  simp [hz, pairing]

/-- Alternate proof of the one-box content formula by direct branch compression. -/
theorem direct_content (a : T) (u : K) (hn : n < Fintype.card T)
    (hμ : μ ∈ shapes n) (hν : ν ∈ shapes (n+1))
    {q : Poly T K} (hq : q ∈ shape T K (n+1) ν) (hb : Branch μ ν) :
    ((Fintype.card T : ℂ) + total ν - total μ ≠ 0) ∧
    ∃ r, ProjectsShape ι n μ (evaluate ι (MvPolynomial.pderiv (a,u) q)) r ∧
      ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι q U)
        (((Fintype.card T : ℂ) + total ν - total μ)⁻¹ • r) := by
  obtain ⟨M,h,hc,hs,rfl⟩ := shape_tensor ι hn (mem_shapes.mp hν) hq
  refine ⟨?_,_,derivative_projects ι h hc (mem_shapes.mp hμ) a u,
    entry_projects ι hn h hc hs (mem_shapes.mp hμ) a u⟩
  rw [← level_content Fintype.card_pos]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Complex.ofReal_ne_zero.mpr (level_pos hn (mem_shapes.mp hμ) hb).ne')

/-- Both projections vanish off the branching graph, even when D+δ is zero. -/
theorem direct_zero (a : T) (u : K) (hn : n < Fintype.card T)
    (hμ : μ ∈ shapes n) (hν : ν ∈ shapes (n+1))
    {q : Poly T K} (hq : q ∈ shape T K (n+1) ν) (hb : ¬Branch μ ν) :
    ProjectsShape ι n μ (fun U => conj (U.val a (ι u)) * evaluate ι q U) 0 ∧
    ProjectsShape ι n μ (evaluate ι (MvPolynomial.pderiv (a,u) q)) 0 := by
  obtain ⟨M,h,hc,hs,rfl⟩ := shape_tensor ι hn (mem_shapes.mp hν) hq
  have hz : evaluate ι (derivativePoly ι μ M a u) = 0 := by
    have he := shapeCoeff_coeff ι μ (pick_columns ι h a (ι u))
    rw [pick_zero hc hs hb] at he
    funext U
    have he' : evaluate ι (shapeCoeff ι μ (pick M a (ι u))) U = 0 := by
      rw [he]
      simp [coeff]
    simp only [derivativePoly, evaluate, map_smul, smul_eq_mul, Pi.zero_apply]
    change _ * evaluate ι (shapeCoeff ι μ (pick M a (ι u))) U = 0
    rw [he',mul_zero]
  refine ⟨zero_projects ι (entry_projects ι hn h hc hs (mem_shapes.mp hμ) a u) ?_,
    zero_projects ι (derivative_projects ι h hc (mem_shapes.mp hμ) a u) hz⟩
  rw [← branch_content ι hc hs]
  exact branchPoly_zero ι (attach_selected ι h a (ι u)) (attach_equivariant hc a (ι u)) hb

end QuantumSwitch.Haar.Dual
