import QuantumSwitch.Haar.Transpositions
import QuantumSwitch.Young.Tensor

/-! # Realizing Young subspaces as homogeneous polynomials -/

open Finset MvPolynomial Equiv Matrix
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n : ℕ} [Fintype K] [DecidableEq K]

/-- The row word stays fixed, and the column word carries a tensor coefficient. -/
def monC (a : Fin n → E) : (Words n K → ℂ) →ₗ[ℂ] Poly E K where
  toFun c := ∑ b, c b • mon a b
  map_add' := by intro v w; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intro z v; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

omit [DecidableEq K] in
theorem monC_apply (a : Fin n → E) (c : Words n K → ℂ) :
    monC a c = ∑ b, c b • mon a b := rfl

theorem monC_single (a : Fin n → E) (b : Words n K) : monC a (Pi.single b 1) = mon a b := by
  simp [monC_apply,Pi.single_apply,ite_smul]

omit [DecidableEq K] in
theorem monC_homogeneous (a : Fin n → E) (c : Words n K → ℂ) :
    (monC a c).IsHomogeneous n := by
  rw [monC_apply]
  exact IsHomogeneous.sum _ _ _ (fun b _ => homogeneous_smul (mon_homogeneous _ _) _)

theorem monC_swap (a : Fin n → E) (r s : Fin n) (c : Words n K → ℂ) :
    monC a (Young.S (Young.wires K n) r s *ᵥ c) = ∑ b, c b • mon a (b ∘ swap r s) := by
  rw [monC_apply]
  let e : Perm (Words n K) :=
    ⟨fun b => b ∘ swap r s, fun b => b ∘ swap r s,
     fun b => funext fun i => by simp, fun b => funext fun i => by simp⟩
  refine Fintype.sum_equiv e _ _ fun b => ?_
  rw [Young.S,Young.wires_mul]
  change _ = c (b ∘ swap r s) • mon a ((b ∘ swap r s) ∘ swap r s)
  rw [show (b ∘ swap r s) ∘ swap r s = b by ext i; simp]

variable [Fintype E] [DecidableEq E]

theorem casimir_monC (a : Fin n → E) (c : Words n K → ℂ) :
    casimir n (monC a c) = monC a (Young.Ω (Young.wires K n) *ᵥ c) := by
  conv_lhs => rw [monC_apply]
  simp only [map_sum,map_smul,casimir_mon,smul_sum,Young.Ω,Young.X,sum_mulVec,monC_swap]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem casimir_schur (a : Fin n → E) (μ : YoungDiagram) (c : Words n K → ℂ) :
    casimir n (monC a (Young.schur K n μ *ᵥ c)) =
    (Young.total μ : ℂ) • monC a (Young.schur K n μ *ᵥ c) := by
  rw [casimir_monC, mulVec_mulVec,Young.schur_omega,smul_mulVec,map_smul]

end QuantumSwitch.Haar
