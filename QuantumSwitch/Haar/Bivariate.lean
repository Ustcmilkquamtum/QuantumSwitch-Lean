import QuantumSwitch.Haar.Evaluation

/-! # Polynomials in two independent frame variables -/

open MvPolynomial Matrix Finset
noncomputable section
namespace QuantumSwitch.Haar

abbrev BiPoly (E K : Type) := MvPolynomial ((E × K) ⊕ (E × K)) ℂ

variable {E K : Type} {n m r s : ℕ} {p q : BiPoly E K}

def bvalue (W V : Matrix E K ℂ) : BiPoly E K →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (fun x => W x.1 x.2) (fun y => V y.1 y.2))

def pureTensor (f g : Poly E K) : BiPoly E K :=
  rename Sum.inl f * rename Sum.inr g

def mixed (x y : E × K) (p : BiPoly E K) : BiPoly E K :=
  pderiv (.inl x) (pderiv (.inr y) p)

@[simp] theorem bvalue_left (W V : Matrix E K ℂ) (x : E × K) :
    bvalue W V (X (.inl x)) = W x.1 x.2 := aeval_X _ _

@[simp] theorem bvalue_right (W V : Matrix E K ℂ) (y : E × K) :
    bvalue W V (X (.inr y)) = V y.1 y.2 := aeval_X _ _

@[simp] theorem bvalue_tensor (W V : Matrix E K ℂ) (f g : Poly E K) :
    bvalue W V (pureTensor f g) = value W f * value V g := by
  rw [pureTensor,map_mul,bvalue,aeval_rename,aeval_rename]
  rfl

theorem tensor_mul (f g h k : Poly E K) :
    pureTensor f g * pureTensor h k = pureTensor (f*h) (g*k) := by
  simp only [pureTensor,map_mul]
  ac_rfl

theorem tensor_smul (c : ℂ) (f g : Poly E K) :
    pureTensor (c • f) g = c • pureTensor f g := by
  rw [pureTensor,pureTensor,map_smul,smul_mul_assoc]

theorem tensor_smul_right (c : ℂ) (f g : Poly E K) :
    pureTensor f (c • g) = c • pureTensor f g := by
  rw [pureTensor,pureTensor,map_smul,mul_smul_comm]

def tensorSpace (A B : Submodule ℂ (Poly E K)) : Submodule ℂ (BiPoly E K) :=
  Submodule.span ℂ {p | ∃ f ∈ A, ∃ g ∈ B, p = pureTensor f g}

theorem tensor_mem {A B : Submodule ℂ (Poly E K)} {f g : Poly E K}
    (hf : f ∈ A) (hg : g ∈ B) : pureTensor f g ∈ tensorSpace A B :=
  Submodule.subset_span ⟨f,hf,g,hg,rfl⟩

theorem tensor_induction {A B : Submodule ℂ (Poly E K)} {P : BiPoly E K → Prop}
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f+g))
    (hs : ∀ (z : ℂ) f, P f → P (z • f))
    (ht : ∀ f ∈ A, ∀ g ∈ B, P (pureTensor f g)) (hp : p ∈ tensorSpace A B) : P p := by
  induction hp using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f,hf,g,hg,rfl⟩ := hv
    exact ht f hf g hg
  | zero => exact hz
  | add f g _ _ hf hg => exact ha f g hf hg
  | smul z f _ hf => exact hs z f hf

/-- Homogeneous in the free entries of each matrix separately. -/
def BiHom (n m : ℕ) (p : BiPoly E K) : Prop :=
  p ∈ tensorSpace (homogeneousSubmodule _ ℂ n) (homogeneousSubmodule _ ℂ m)

namespace BiHom

theorem tensor {f g : Poly E K} (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous m) :
    BiHom n m (pureTensor f g) := tensor_mem hf hg

theorem zero (n m : ℕ) : BiHom n m (0 : BiPoly E K) := Submodule.zero_mem _

theorem add (hp : BiHom n m p) (hq : BiHom n m q) : BiHom n m (p+q) :=
  Submodule.add_mem _ hp hq

theorem smul (hp : BiHom n m p) (c : ℂ) : BiHom n m (c • p) :=
  Submodule.smul_mem _ c hp

theorem sum {I : Type} (S : Finset I) {f : I → BiPoly E K}
    (h : ∀ i ∈ S, BiHom n m (f i)) : BiHom n m (∑ i ∈ S, f i) :=
  Submodule.sum_mem _ h

theorem induction {P : BiPoly E K → Prop}
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f+g)) (hs : ∀ (z : ℂ) f, P f → P (z • f))
    (ht : ∀ (f : Poly E K), f.IsHomogeneous n →
      ∀ (g : Poly E K), g.IsHomogeneous m → P (pureTensor f g)) (hp : BiHom n m p) : P p :=
  tensor_induction hz ha hs ht hp

theorem mul (hp : BiHom n m p) (hq : BiHom r s q) : BiHom (n+r) (m+s) (p*q) := by
  refine BiHom.induction (P := fun p => BiHom (n+r) (m+s) (p*q)) ?_ ?_ ?_ ?_ hp
  · rw [zero_mul]; exact zero _ _
  · intro f g hf hg; rw [add_mul]; exact hf.add hg
  · intro z f hf; rw [smul_mul_assoc]; exact hf.smul z
  intro f hf g hg
  refine BiHom.induction (P := fun q => BiHom (n+r) (m+s) (pureTensor f g * q)) ?_ ?_ ?_ ?_ hq
  · rw [mul_zero]; exact zero _ _
  · intro a b ha hb; rw [mul_add]; exact ha.add hb
  · intro z a ha; rw [mul_smul_comm]; exact ha.smul z
  intro u hu v hv
  rw [tensor_mul]
  exact tensor (hf.mul hu) (hg.mul hv)

theorem const (c : ℂ) : BiHom 0 0 (C c : BiPoly E K) := by
  simpa [pureTensor] using tensor (isHomogeneous_C (E × K) c)
    (isHomogeneous_one (E × K) ℂ)

theorem left_X (x : E × K) : BiHom 1 0 (X (.inl x) : BiPoly E K) := by
  simpa [pureTensor] using tensor (isHomogeneous_X ℂ x) (isHomogeneous_one (E × K) ℂ)

theorem right_X (y : E × K) : BiHom 0 1 (X (.inr y) : BiPoly E K) := by
  simpa [pureTensor] using tensor (isHomogeneous_one (E × K) ℂ) (isHomogeneous_X ℂ y)

end BiHom
end QuantumSwitch.Haar
