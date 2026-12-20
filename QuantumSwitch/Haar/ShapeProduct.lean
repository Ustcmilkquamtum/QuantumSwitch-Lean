import QuantumSwitch.Haar.Shapes

/-! # The exact one-box support of conjugate multiplication and differentiation -/

open Finset Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype K] [DecidableEq K] {n : ℕ} {μ ν : YoungDiagram}
    (ι : K ↪ E) {p q : Poly E K}

theorem schur_ip_zero (hne : μ ≠ ν) (a b : Words n E) (c d : Words n K → ℂ) :
    (full ι).ip (monC a (Young.schur K n μ *ᵥ c)) (monC b (Young.schur K n ν *ᵥ d)) = 0 := by
  rw [coefficients_mean]
  refine congrArg (fun M : Matrix (Words n E) (Words n E) ℂ => M b a)
    (mean_off_diagonal μ _ ?_ ?_)
  · rw [Matrix.mul_vecMulVec,mulVec_mulVec,include_schur,mulVec_mulVec,
      Matrix.mul_assoc,Young.schur_orthogonal _ _ hne]
    simp
  · have hh : Young.schur E n μ *ᵥ (includeWord ι n *ᵥ (Young.schur K n μ *ᵥ c)) =
        includeWord ι n *ᵥ (Young.schur K n μ *ᵥ c) := by
      rw [mulVec_mulVec,include_schur,mulVec_mulVec,Matrix.mul_assoc,Young.schur_square,
        ← mulVec_mulVec]
    have he := congrArg star hh
    rw [Matrix.star_mulVec (Young.schur E n μ),Young.schur_adjoint] at he
    rw [Matrix.vecMulVec_mul,he]

theorem shape_orthogonal (hp : p ∈ shape E K n μ) (hq : q ∈ shape E K n ν)
    (hne : μ ≠ ν) : (full ι).ip p q = 0 := by
  refine shape_induction (P := fun f => (full ι).ip f q = 0)
    (by simp) ?_ ?_ ?_ hp
  · intro f g hf hg; rw [Model.ip_add_left,hf,hg,add_zero]
  · intro z f hf; rw [Model.ip_smul_left,hf,mul_zero]
  intro a c
  refine shape_induction (P := fun g => (full ι).ip (monC a (Young.schur K n μ *ᵥ c)) g = 0)
    (by simp) ?_ ?_ (fun b d => schur_ip_zero ι hne a b c d) hq
  · intro f g hf hg; rw [Model.ip_add,hf,hg,add_zero]
  · intro z f hf; rw [Model.ip_smul,hf,mul_zero]

theorem multiply_shape (a : E) (i : K) (hp : p ∈ shape E K n μ)
    (hq : q ∈ shape E K (n+1) ν) (hb : ¬ Young.Branch μ ν) :
    (full ι).ip (X (a,i) * p) q = 0 := by
  refine shape_induction (P := fun f => (full ι).ip (X (a,i) * f) q = 0)
    (by simp) ?_ ?_ ?_ hp
  · intro f g hf hg; rw [mul_add,Model.ip_add_left,hf,hg,add_zero]
  · intro z f hf; rw [mul_smul_comm,Model.ip_smul_left,hf,mul_zero]
  intro b c
  rw [one_box,Model.ip_sum_left]
  refine sum_eq_zero fun ξ _ => ?_
  by_cases h : ξ = ν
  · subst ξ
    rw [mulVec_mulVec,mulVec_mulVec,append_zero i hb,zero_mulVec,map_zero,Model.ip_zero_left]
  exact shape_orthogonal ι (shape_mem _ _ _) hq h

end QuantumSwitch.Haar
