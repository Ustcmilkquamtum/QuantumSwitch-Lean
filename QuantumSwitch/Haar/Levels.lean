import QuantumSwitch.Haar.Coefficients
import QuantumSwitch.Haar.Model

/-!
# Orthogonal levels indexed by total content

We combine diagrams with equal total content. This suffices for phases
and for the correction term without assuming simple Casimir spectrum.
-/

open Finset Matrix MvPolynomial
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype K] [DecidableEq K] {n : ℕ} {t : ℤ}

def levels (n : ℕ) : Finset ℤ := (Young.shapes n).image Young.total

def level (E K : Type) [Fintype K] [DecidableEq K] (n : ℕ) (t : ℤ) :
    Submodule ℂ (Poly E K) :=
  Submodule.span ℂ {p | ∃ μ ∈ Young.shapes n, Young.total μ = t ∧
    ∃ (a : Fin n → E) (c : Words n K → ℂ), p = monC a (Young.schur K n μ *ᵥ c)}

theorem in_level (a : Fin n → E) (c : Words n K → ℂ) {μ : YoungDiagram}
    (hm : μ ∈ Young.shapes n) (ht : Young.total μ = t) :
    monC a (Young.schur K n μ *ᵥ c) ∈ level E K n t :=
  Submodule.subset_span ⟨μ,hm,ht,a,c,rfl⟩

theorem level_induction {p : Poly E K} {P : Poly E K → Prop} (h₀ : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (z : ℂ) f, P f → P (z • f))
    (hm : ∀ μ ∈ Young.shapes n, Young.total μ = t →
      ∀ (a : Fin n → E) (c : Words n K → ℂ), P (monC a (Young.schur K n μ *ᵥ c)))
    (hp : p ∈ level E K n t) : P p := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ,hμ,ht,a,c,rfl⟩ := hf
    exact hm μ hμ ht a c
  | zero => exact h₀
  | add p q _ _ hf hg => exact ha p q hf hg
  | smul z p _ hf => exact hs z p hf

theorem level_homogeneous {p : Poly E K} (hp : p ∈ level E K n t) :
    p.IsHomogeneous n := by
  apply level_induction (P := fun f => f.IsHomogeneous n) (isHomogeneous_zero _ _ _)
    (fun _ _ hf hg => hf.add hg) (fun z _ hf => homogeneous_smul hf z) _ hp
  exact fun _ _ _ a c => monC_homogeneous _ _

theorem split_levels {p : Poly E K} (hp : p.IsHomogeneous n) :
    ∃ f : ℤ → Poly E K, (∀ t, f t ∈ level E K n t) ∧ ∑ t ∈ levels n, f t = p := by
  refine mon_induction (P := fun g => ∃ f : ℤ → Poly E K, (∀ t, f t ∈ level E K n t) ∧
    ∑ t ∈ levels n, f t = g) ?_ ?_ ?_ ?_ hp
  · exact ⟨fun _ => 0,fun t => (level E K n t).zero_mem,by simp⟩
  · rintro f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨fun t => u t + v t,fun t => (level E K n t).add_mem (hu t) (hv t),sum_add_distrib⟩
  · rintro z f ⟨u,hu,rfl⟩
    exact ⟨fun t => z • u t,fun t => (level E K n t).smul_mem z (hu t),smul_sum.symm⟩
  intro a b
  let c : Words n K → ℂ := Pi.single b 1
  refine ⟨fun t => ∑ μ ∈ Young.shapes n with Young.total μ = t,
      monC a (Young.schur K n μ *ᵥ c),?_,?_⟩
  · intro t
    apply Submodule.sum_mem
    intro μ hm
    exact in_level a c (mem_filter.mp hm).1 (mem_filter.mp hm).2
  rw [levels,sum_fiberwise_of_maps_to (fun _ hm => mem_image_of_mem Young.total hm),
    ← map_sum,← sum_mulVec,Young.schur_sum,one_mulVec]
  exact monC_single a b

variable [Fintype E] [DecidableEq E]

theorem level_casimir {p : Poly E K} (hp : p ∈ level E K n t) :
    casimir n p = (t : ℂ) • p := by
  refine level_induction (P := fun p => casimir n p = (t : ℂ) • p) (by simp) ?_ ?_ ?_ hp
  · intro f g hf hg; rw [map_add,hf,hg,smul_add]
  · intro z f hf; rw [map_smul,hf,smul_comm]
  rintro μ _ rfl a c
  exact casimir_schur _ _ _

theorem level_orthogonal {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    (M : Model E K L) {p q : Poly E K} {s : ℤ} (hp : p ∈ level E K n s)
    (hq : q ∈ level E K n t) (hne : s ≠ t) : M.ip p q = 0 :=
  M.orthogonal (level_casimir hp) (level_casimir hq) hne

end QuantumSwitch.Haar
