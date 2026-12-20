import Accuracy.Lower.Rare.Flags
import Accuracy.Lower.Rare.Prescribed
import Accuracy.Lower.Frame.Coercive

/-!
# Any input activates with probability at most p

The local selected effect is exactly diagonal. Its entries are p
on the enabled subspace and zero on the disabled subspace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Bound rowTable gram_energy)
open scoped ComplexConjugate Kronecker

private theorem row_gram {E : Type} [Fintype E] {T : Register}
    (A : E → CMatrix T) (x y : Unit × T) :
    let M := rowTable (T := T) (fun _ : Unit => A)
    (Mᴴ * M) x y = (∑ e, (A e)ᴴ * A e) x.2 y.2 := by
  simp only [rowTable,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.of_apply,Matrix.sum_apply]

theorem diagonal_bound {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : Matrix Y X ℂ) (f : X → ℝ) {p : ℝ} (h : ∀ x, f x ≤ p)
    (he : Mᴴ * M = Matrix.diagonal (fun i => (f i : ℂ))) :
    Bound p M := by
  intro v
  have hm : (Matrix.diagonal (fun i => (f i : ℂ))) *ᵥ v =
      fun i => f i * v i := by
    funext i
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
  have hd : weight (M *ᵥ v) = ∑ i, f i * ‖v i‖^2 := by
    apply Complex.ofReal_injective
    rw [← gram_energy,he,hm,overlap,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    ring
  rw [hd,weight,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

variable {k : ℕ} {E : Type} [Fintype E] (A : Branches k E) (P : Probability) (l : Bit)

theorem active_effect :
    (∑ e, (selectOps (T := Wire k) A.active (A.kraus P l) e)ᴴ * selectOps (T := Wire k) A.active (A.kraus P l) e) =
      ((labelGate P l true)ᴴ * labelGate P l true) ⊗ₖ (1 : CMatrix (Fin k)) := by
  rw [← A.effect]
  apply Finset.sum_congr rfl
  intro e _
  cases h : A.active e <;> simp [selectOps,h]

theorem active_bound :
    Bound P.p (rowTable (T := Wire k) (fun _ : Unit => selectOps (T := Wire k) A.active (A.kraus P l))) := by
  let f (x : Unit × Code k) := (P.amplitude (enabled l x.2.1.1) true)^2
  apply diagonal_bound _ f
  · intro x
    unfold f
    cases h : enabled l x.2.1.1
    · simpa [Probability.amplitude] using P.nonneg
    · simp [Probability.amplitude,Probability.root_sq]
  · ext ⟨⟨⟩,x,i⟩ ⟨⟨⟩,y,j⟩
    rw [row_gram,active_effect,Matrix.kroneckerMap_apply,label_gram]
    by_cases h : x = y
    · subst y
      by_cases e : i = j <;> simp [Matrix.one_apply,f,e]
    · simp [h]

end QuantumSwitch.Accuracy.Lower.Rare
