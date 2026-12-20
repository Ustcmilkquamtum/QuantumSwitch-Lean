import QuantumSwitch.Young.Calculus

/-! # Functional calculus with extra registers -/

open Equiv Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E F G : Type} [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {σ : Perm (Fin n) →* Matrix F F ℂ}

theorem lift_X (D : Matrix F E ℂ) (hd : ∀ i j, S σ i j * D = D * S ρ i j) (i : Fin n) :
    X σ i * D = D * X ρ i := by
  rw [X, X, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => hd _ _

theorem cut_natural (h : UnitaryRep ρ) (h' : UnitaryRep σ)
    (D : Matrix F E ℂ) (hd : ∀ i, X σ i * D = D * X ρ i) (p : (Fin n → ℤ) → Prop) :
    cut h' p * D = D * cut h p := by
  unfold cut
  apply spectral_natural _ _ _ hd

variable (E) in
def embed (a : G) : Matrix (G × E) E ℂ :=
  Matrix.of fun p x => if p = (a,x) then 1 else 0

omit [Fintype F] [DecidableEq F] in
theorem mul_embed (D : Matrix F (G × E) ℂ) (a : G) (i : F) (j : E) :
    (D * embed E a) i j = D i (a,j) := by
  simp [Matrix.mul_apply, embed]

omit [Fintype F] [DecidableEq F] [Fintype G] in
theorem embed_mul (D : Matrix E F ℂ) (a b : G) (i : E) (j : F) :
    (embed E a * D) (b,i) j = if b = a then D i j else 0 := by
  simp [Matrix.mul_apply, embed, ite_and, ite_mul, Finset.sum_ite_irrel]

theorem amplify_embed (D : Matrix E E ℂ) (a : G) :
    ((1 : Matrix G G ℂ) ⊗ₖ D) * embed E a = embed E a * D := by
  ext ⟨b,i⟩ j
  rw [mul_embed, embed_mul, kronecker_apply, Matrix.one_apply]
  simp

theorem amplify_cut {τ : Perm (Fin n) →* Matrix (G × E) (G × E) ℂ}
    (h : UnitaryRep ρ) (h' : UnitaryRep τ)
    (hc : ∀ g, τ g = (1 : Matrix G G ℂ) ⊗ₖ ρ g) (p : (Fin n → ℤ) → Prop) :
    cut h' p = (1 : Matrix G G ℂ) ⊗ₖ cut h p := by
  ext i ⟨a,j⟩
  have hd : ∀ r s, S τ r s * embed E a = embed E a * S ρ r s := by
    intro r s
    rw [S, S, hc, amplify_embed]
  have he := cut_natural h h' (embed E a) (lift_X _ hd) p
  rw [← amplify_embed] at he
  rw [← mul_embed (cut h' p) a, he, mul_embed]

end QuantumSwitch.Young
