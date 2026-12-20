import QuantumSwitch.Haar.ShapeMean

/-! # Column Schur spaces and the orthogonal direct-sum decomposition -/

open Finset Matrix MvPolynomial
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype K] [DecidableEq K] {n : ℕ} {μ ν : YoungDiagram}

/-- Column Schur space of a prescribed shape. Equal contents do not identify shapes. -/
def shape (E K : Type) [Fintype K] [DecidableEq K] (n : ℕ) (μ : YoungDiagram) :
    Submodule ℂ (Poly E K) :=
  Submodule.span ℂ {p | ∃ (a : Fin n → E) (c : Words n K → ℂ),
    p = monC a (Young.schur K n μ *ᵥ c)}

theorem shape_mem (a : Fin n → E) (c : Words n K → ℂ) (μ : YoungDiagram) :
    monC a (Young.schur K n μ *ᵥ c) ∈ shape E K n μ :=
  Submodule.subset_span ⟨a,c,rfl⟩

theorem shape_induction {p : Poly E K} {P : Poly E K → Prop} (h₀ : P 0)
    (ha : ∀ f g, P f → P g → P (f + g))
    (hs : ∀ (z : ℂ) f, P f → P (z • f))
    (hm : ∀ (a : Fin n → E) (c : Words n K → ℂ), P (monC a (Young.schur K n μ *ᵥ c)))
    (hp : p ∈ shape E K n μ) : P p := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,c,rfl⟩ := hf
    exact hm a c
  | zero => exact h₀
  | add p q _ _ hf hg => exact ha p q hf hg
  | smul z p _ hf => exact hs z p hf

theorem shape_le_level (hm : μ ∈ Young.shapes n) : shape E K n μ ≤ level E K n (Young.total μ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,c,rfl⟩
  exact in_level a c hm rfl

theorem split_shapes {p : Poly E K} (hp : p.IsHomogeneous n) :
    ∃ f : YoungDiagram → Poly E K, (∀ μ, f μ ∈ shape E K n μ) ∧
      ∑ μ ∈ Young.shapes n, f μ = p := by
  refine mon_induction (P := fun g => ∃ f : YoungDiagram → Poly E K,
    (∀ μ, f μ ∈ shape E K n μ) ∧ ∑ μ ∈ Young.shapes n, f μ = g) ?_ ?_ ?_ ?_ hp
  · exact ⟨fun _ => 0,fun μ => (shape E K n μ).zero_mem,by simp⟩
  · rintro f g ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨fun μ => u μ + v μ,fun μ => (shape E K n μ).add_mem (hu μ) (hv μ),sum_add_distrib⟩
  · rintro z f ⟨u,hu,rfl⟩
    exact ⟨fun μ => z • u μ,fun μ => (shape E K n μ).smul_mem z (hu μ),smul_sum.symm⟩
  intro a b
  let c : Words n K → ℂ := Pi.single b 1
  refine ⟨fun μ => monC a (Young.schur K n μ *ᵥ c),shape_mem a c,?_⟩
  rw [← map_sum,← sum_mulVec,Young.schur_sum,one_mulVec]
  exact monC_single a b

end QuantumSwitch.Haar
