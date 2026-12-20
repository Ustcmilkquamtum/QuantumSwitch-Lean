import QuantumSwitch.Haar.Bivariate

/-! # Mixed differentiation before restriction to isometries -/

open MvPolynomial Finset
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n m : ℕ} {p : BiPoly E K}

theorem pderiv_other {σ τ : Type} (j : σ → τ) (y : τ) (hj : ∀ z, j z ≠ y)
    (p : MvPolynomial σ ℂ) : pderiv y (rename j p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg,add_zero]
  | mul_X f z hf => rw [map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne (hj z)]; simp

theorem pderiv_left (x : E × K) (f g : Poly E K) :
    pderiv (.inl x) (pureTensor f g) = pureTensor (pderiv x f) g := by
  rw [pureTensor,pderiv_mul,pderiv_rename Sum.inl_injective,
    pderiv_other Sum.inr _ (fun z => Sum.inr_ne_inl),mul_zero,add_zero]
  rfl

theorem pderiv_right (y : E × K) (f g : Poly E K) :
    pderiv (.inr y) (pureTensor f g) = pureTensor f (pderiv y g) := by
  rw [pureTensor,pderiv_mul,pderiv_rename Sum.inr_injective,
    pderiv_other Sum.inl _ (fun z => Sum.inl_ne_inr),zero_mul,zero_add]
  rfl

theorem mixed_tensor (x y : E × K) (f g : Poly E K) :
    mixed x y (pureTensor f g) = pureTensor (pderiv x f) (pderiv y g) := by
  rw [mixed,pderiv_right,pderiv_left]

@[simp] theorem mixed_zero (x y : E × K) : mixed x y 0 = 0 := by simp [mixed]

theorem mixed_add (x y : E × K) (p q : BiPoly E K) :
    mixed x y (p+q) = mixed x y p + mixed x y q := by simp [mixed]

theorem mixed_smul (x y : E × K) (c : ℂ) (p : BiPoly E K) :
    mixed x y (c • p) = c • mixed x y p := by simp [mixed]

theorem mixed_sum {A : Type} (x y : E × K) (s : Finset A) (f : A → BiPoly E K) :
    mixed x y (∑ i ∈ s, f i) = ∑ i ∈ s, mixed x y (f i) := by simp [mixed]

theorem BiHom.mixed_degree (hp : BiHom n m p) (x y : E × K) :
    BiHom (n-1) (m-1) (mixed x y p) ∧ (n = 0 ∨ m = 0 → mixed x y p = 0) := by
  refine BiHom.induction (P := fun p => BiHom (n-1) (m-1) (mixed x y p) ∧
    (n = 0 ∨ m = 0 → mixed x y p = 0)) ?_ ?_ ?_ ?_ hp
  · rw [mixed_zero]; exact ⟨zero _ _,fun _ => rfl⟩
  · intro f g hf hg
    rw [mixed_add]
    exact ⟨hf.1.add hg.1,fun h => by rw [hf.2 h,hg.2 h,add_zero]⟩
  · intro z f hf
    rw [mixed_smul]
    exact ⟨hf.1.smul z,fun h => by rw [hf.2 h,smul_zero]⟩
  intro f hf g hg
  rw [mixed_tensor]
  have hu := homogeneous_derivative x hf
  have hv := homogeneous_derivative y hg
  refine ⟨tensor hu.1 hv.1,?_⟩
  rintro (h | h)
  · simp [hu.2 h,pureTensor]
  · simp [hv.2 h,pureTensor]

end QuantumSwitch.Haar
