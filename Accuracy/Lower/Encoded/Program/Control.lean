import Accuracy.Lower.Encoded.Program.Serial

/-!
# The controlled double contraction and its visible success flag
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] {k : ℕ}
    (A : I → Matrix (Fin k) (Fin k × H) ℂ) (τ : Probability)

def controlled (p : I × I) : Matrix (View k) (View k × H × H) ℂ :=
  Matrix.of fun y x =>
    success τ (entry (A p.1) x.2.1) (entry (A p.2) x.2.2) y x.1

def flipBoth : Label ≃ Label :=
  Equiv.ofBijective (flips both)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨flips_injective both,rfl⟩)

def byAddress (k : ℕ) (H : Type) : Address × Fin k × H × H ≃ View k × H × H where
  toFun x := ((x.1.1,x.1.2,x.2.1),x.2.2)
  invFun x := ((x.1.1,x.1.2.1),x.1.2.2,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def resultAddr (k : ℕ) : Address × Fin k ≃ View k where
  toFun x := (x.1.1,flipBoth x.1.2,x.2)
  invFun x := ((x.1,flipBoth.symm x.2.1),x.2.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def click (τ : Probability) (a : Address) : ℂ := if a.2.1 = both then (τ.root : ℂ) else 0

omit [Fintype I] [Fintype H] [DecidableEq H] in
theorem controlled_at (p : I × I) (a b : Address) (x : Fin k × H × H) (y : Fin k) :
    controlled A τ p (resultAddr k (a,y)) (byAddress k H (b,x)) =
      if a = b then click τ a * ordered A a.1 p y x else 0 := by
  change success τ (entry (A p.1) x.2.1) (entry (A p.2) x.2.2)
    (a.1,flips both a.2,y) (b.1,b.2,x.1) = _
  rw [success,dress_apply,switchOp_apply]
  by_cases hab : a = b
  · subst b
    by_cases ha : a.1 = 0 <;>
      simp [click,ordered,serial,exchange,ha,apply_ite Complex.ofReal]
  · rw [ite_eq_right hab]
    by_cases hu : a.1 = b.1
    · have hn : a.2 ≠ b.2 := fun he => hab (Prod.ext hu he)
      rw [ite_eq_right ((flips_injective both).ne hn),zero_mul]
    · rw [ite_eq_right hu,mul_zero]

omit [Fintype I] [DecidableEq H] in
theorem controlled_run (p : I × I) (a : Address) (u : View k × H × H → ℂ) :
    (fun y => (controlled A τ p *ᵥ u) (resultAddr k (a,y))) =
      click τ a • (ordered A a.1 p *ᵥ fun x => u (byAddress k H (a,x))) := by
  funext y
  rw [Matrix.mulVec,dotProduct,← (byAddress k H).sum_comp,Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · simp only [controlled_at,ite_true,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Finset.mul_sum,mul_assoc]
  · intro b _ hb
    simp [controlled_at,Ne.symm hb]
  · simp

theorem click_size (a : Address) : ‖click τ a‖^2 ≤ τ.p := by
  by_cases h : a.2.1 = both
  · simp [click,h,abs_of_nonneg τ.root_nonneg,τ.root_sq]
  · simpa [click,h] using τ.nonneg

theorem controlled_size {a : ℝ} (h : Limited a A) (ha : 0 ≤ a) :
    Limited (τ.p*a^2) (controlled A τ) := by
  intro u
  have hw (p : I × I) :
      weight (controlled A τ p *ᵥ u) =
        ∑ b : Address, ‖click τ b‖^2 *
          weight (ordered A b.1 p *ᵥ fun x => u (byAddress k H (b,x))) := by
    rw [← weight_reindex (resultAddr k),weight_prod]
    simp only [controlled_run,weight_scale]
  simp only [hw]
  rw [Finset.sum_comm,← weight_reindex (byAddress k H) u,weight_prod,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul (click_size τ b) (ordered_size h ha b.1 _)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _) τ.nonneg

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
