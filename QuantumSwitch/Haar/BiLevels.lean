import QuantumSwitch.Haar.Bivariate
import QuantumSwitch.Haar.Band

/-! # Simultaneous resolution by the two column actions -/

open Finset Matrix MvPolynomial
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype K] [DecidableEq K]
  {n m : ℕ} {p : BiPoly E K}

/-- Total contents in the two variables. -/
abbrev Tone := ℤ × ℤ

def tones (n m : ℕ) : Finset Tone := levels n ×ˢ levels m

def component (E K : Type) [Fintype K] [DecidableEq K] (n m : ℕ)
    (t : Tone) : Submodule ℂ (BiPoly E K) :=
  tensorSpace (level E K n t.1) (level E K m t.2)

theorem component_degree {t : Tone} (hp : p ∈ component E K n m t) :
    BiHom n m p := by
  refine tensor_induction (P := BiHom n m) (BiHom.zero _ _) (fun _ _ => BiHom.add)
    (fun z _ hf => hf.smul z) ?_ hp
  exact fun _ hf _ hg => BiHom.tensor (level_homogeneous hf) (level_homogeneous hg)

theorem split_tones (hp : BiHom n m p) :
    ∃ f : Tone → BiPoly E K, (∀ t, f t ∈ component E K n m t) ∧
      ∑ t ∈ tones n m, f t = p := by
  refine BiHom.induction (P := fun p => ∃ f : Tone → BiPoly E K,
    (∀ t, f t ∈ component E K n m t) ∧ ∑ t ∈ tones n m, f t = p) ?_ ?_ ?_ ?_ hp
  · exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
  · rintro p q ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨fun t => f t + g t,fun t => Submodule.add_mem _ (hf t) (hg t),sum_add_distrib⟩
  · rintro c p ⟨f,hf,rfl⟩
    exact ⟨fun t => c • f t,fun t => Submodule.smul_mem _ c (hf t),smul_sum.symm⟩
  intro f hf g hg
  obtain ⟨u,hu,rfl⟩ := split_levels hf
  obtain ⟨v,hv,rfl⟩ := split_levels hg
  refine ⟨fun t => pureTensor (u t.1) (v t.2),fun t => tensor_mem (hu _) (hv _),?_⟩
  simp only [tones,sum_product,pureTensor,map_sum,sum_mul,mul_sum]
  exact sum_comm

/-- A degree pair in which a negative entry denotes the zero space. -/
def Lowered (n m : ℕ) (q : BiPoly E K) : Prop :=
  BiHom (n-1) (m-1) q ∧ (n = 0 ∨ m = 0 → q = 0)

namespace Lowered

omit [Fintype K] [DecidableEq K] in
theorem zero (n m : ℕ) : Lowered n m (0 : BiPoly E K) :=
  ⟨BiHom.zero _ _,fun _ => rfl⟩

omit [Fintype K] [DecidableEq K] in
theorem add {q : BiPoly E K} (hp : Lowered n m p) (hq : Lowered n m q) :
    Lowered n m (p+q) := ⟨hp.1.add hq.1,fun h => by rw [hp.2 h,hq.2 h,add_zero]⟩

omit [Fintype K] [DecidableEq K] in
theorem smul (hp : Lowered n m p) (c : ℂ) : Lowered n m (c • p) :=
  ⟨hp.1.smul c,fun h => by rw [hp.2 h,smul_zero]⟩

omit [Fintype K] [DecidableEq K] in
theorem sum {A : Type} (s : Finset A) {F : A → BiPoly E K}
    (hF : ∀ i ∈ s, Lowered n m (F i)) : Lowered n m (∑ i ∈ s, F i) :=
  ⟨BiHom.sum s (fun i hi => (hF i hi).1),fun h => sum_eq_zero fun i hi => (hF i hi).2 h⟩

theorem split (hp : Lowered n m p) :
    ∃ f : Tone → BiPoly E K, (∀ t, f t ∈ component E K (n-1) (m-1) t) ∧
      (∀ t, n = 0 ∨ m = 0 → f t = 0) ∧ ∑ t ∈ tones (n-1) (m-1), f t = p := by
  by_cases h : n = 0 ∨ m = 0
  · exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun _ _ => rfl,by simp [hp.2 h]⟩
  obtain ⟨f,hf,he⟩ := split_tones hp.1
  exact ⟨f,hf,fun _ e => (h e).elim,he⟩

end Lowered
end QuantumSwitch.Haar
