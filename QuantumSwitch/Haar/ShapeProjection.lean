import QuantumSwitch.Haar.ShapeProduct
import QuantumSwitch.Haar.Projection

/-! # Projection onto an individual Schur type in Haar L² -/

open Finset Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype K] [DecidableEq K] {n : ℕ} {μ ν : YoungDiagram}
  (ι : K ↪ E) {p q : Poly E K}

/-- The projection is represented by a polynomial. Its value is unique in L². -/
def ProjectsShape (n : ℕ) (μ : YoungDiagram) (f : Frame E → ℂ) (r : Poly E K) : Prop :=
  r ∈ shape E K n μ ∧ ∀ p ∈ shape E K n μ, (full ι).ip p r = pairing (evaluate ι p) f

theorem projection_unique {f : Frame E → ℂ} (hp : ProjectsShape ι n μ f p)
    (hq : ProjectsShape ι n μ f q) :
    mass (evaluate ι (p-q)) = 0 := by
  have hw := (shape E K n μ).sub_mem hp.1 hq.1
  have h : (full ι).ip (p-q) (p-q) = 0 := by
    rw [Model.ip_sub,hp.2 _ hw,hq.2 _ hw,sub_self]
  change pairing (evaluate ι (p-q)) (evaluate ι (p-q)) = 0 at h
  rw [pairing_sq,Complex.ofReal_eq_zero] at h
  exact h

theorem shape_projection (hm : μ ∈ Young.shapes n) (hq : q.IsHomogeneous n) :
    ∃ r, ProjectsShape ι n μ (evaluate ι q) r := by
  classical
  obtain ⟨v,hv,hs⟩ := split_shapes hq
  refine ⟨v μ,hv _,?_⟩
  intro p hp
  change (full ι).ip p _ = (full ι).ip p q
  rw [← hs,Model.ip_sum]
  exact (sum_eq_single_of_mem μ hm (fun i _ hi => shape_orthogonal ι hp (hv i) hi.symm)).symm

omit [DecidableEq E] [Nonempty E] in
theorem content_positive (hn : n < Fintype.card E) (hm : μ ∈ Young.shapes n)
    (hb : Young.Branch μ ν) :
    0 < (Fintype.card E:ℤ) + Young.total ν - Young.total μ := by
  have h := branch_band hm rfl rfl hb
  rw [abs_le] at h
  omega

theorem conjugate_ip (a : E) (i : K) (p q : Poly E K) :
    pairing (evaluate ι p) (fun V => conj (V.val a (ι i)) * evaluate ι q V) =
      (full ι).ip (X (a,i) * p) q := by
  rw [pairing_factor]
  change _ = pairing (evaluate ι (X (a,i) * p)) (evaluate ι q)
  unfold evaluate
  simp only [map_mul,value_X]
  rfl

/-- If a box cannot be removed, both projected vectors vanish. -/
theorem projections_zero (a : E) (i : K) (hm : μ ∈ Young.shapes n)
    (hv : ν ∈ Young.shapes (n+1)) (hq : q ∈ shape E K (n+1) ν)
    (hb : ¬ Young.Branch μ ν) :
    ProjectsShape ι n μ (fun V => conj (V.val a (ι i)) * evaluate ι q V) 0 ∧
    ProjectsShape ι n μ (evaluate ι (pderiv (a,i) q)) 0 := by
  constructor
  · refine ⟨Submodule.zero_mem _,fun p hp => ?_⟩
    rw [Model.ip_zero,conjugate_ip,multiply_shape ι a i hp hq hb]
  · refine ⟨Submodule.zero_mem _,fun p hp => ?_⟩
    change (full ι).ip p 0 = (full ι).ip p (pderiv (a,i) q)
    rw [Model.ip_zero,adjoint_block ι a i (level_casimir (shape_le_level hm hp))
      (level_casimir (shape_le_level hv hq)),multiply_shape ι a i hp hq hb,mul_zero]

/-- Haar multiplication by a conjugate matrix entry in a fixed Schur block. -/
theorem projections_content (a : E) (i : K) (hn : n < Fintype.card E)
    (hm : μ ∈ Young.shapes n) (hv : ν ∈ Young.shapes (n+1))
    (hq : q ∈ shape E K (n+1) ν) (hb : Young.Branch μ ν) :
    ∃ r, ProjectsShape ι n μ (evaluate ι (pderiv (a,i) q)) r ∧
      ProjectsShape ι n μ (fun V => conj (V.val a (ι i)) * evaluate ι q V)
        (((Fintype.card E : ℂ) + Young.total ν - Young.total μ)⁻¹ • r) := by
  have hne : (Fintype.card E:ℂ) + Young.total ν - Young.total μ ≠ 0 :=
    by exact_mod_cast (content_positive hn hm hb).ne'
  have hd : (pderiv (a,i) q).IsHomogeneous n :=
    (homogeneous_derivative _ (level_homogeneous (shape_le_level hv hq))).1
  obtain ⟨r,hr⟩ := shape_projection ι hm hd
  refine ⟨r,hr,Submodule.smul_mem _ _ hr.1,?_⟩
  intro p hp
  rw [Model.ip_smul,hr.2 _ hp,projected_block ι a i
    (level_casimir (shape_le_level hm hp)) (level_casimir (shape_le_level hv hq)) hne,
    div_eq_mul_inv,mul_comm]
  rfl

end QuantumSwitch.Haar
