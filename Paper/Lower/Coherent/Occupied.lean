import Paper.Lower.Coherent.Spectator
import Paper.Lower.Environment.Window

/-!
# The occupied-record cutoff and changes of occupied order
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ}

theorem occupied_sum' (k : ℕ) :
    Environment.window R m k = ∑ μ ∈ small m k, schur R m μ := by
  apply ext_joint (wires_unitary R m)
  intro x v hv h
  have hx : Young.Weight (wires R m) x := ⟨v,hv,h⟩
  rw [Environment.window,rowCut,colCut,← mulVec_mulVec,cut_apply _ _ h,sum_mulVec]
  simp_rw [schur, fun μ => sector_apply (wires_unitary R m) μ h]
  classical
  change cut (wires_unitary R m) (fun z => (shapeOf z).rowLen 0 ≤ k) *ᵥ
    (if (diagram x).colLen 0 ≤ k then v else 0) = _
  split
  · rw [cut_apply _ _ h]
    change (if (diagram x).rowLen 0 ≤ k then v else 0) = _
    simp_all only [small,Finset.sum_ite_eq,Finset.mem_filter,mem_shapes,hx.size
      (wires_unitary R m), and_true,true_and]
  · rw [mulVec_zero]
    simp_all [small]

theorem window_eq (k : ℕ) :
    window R m k = (1 : CMatrix (Fin (m+1))) ⊗ₖ Environment.window R m k := by
  rw [window,occupied_sum']
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.sum_apply,occupiedPart,kronecker_apply, Finset.mul_sum]

theorem window_entry (k : ℕ) (g : Equiv.Perm (Fin m)) (x y : Words m R) :
    Environment.window R m k (x ∘ g) (y ∘ g) = Environment.window R m k x y := by
  have h := congrArg (fun D => D x (y ∘ g))
    (Environment.window_perm (R := R) (k := k) g).eq.symm
  have he (z : Words m R) : x = z ∘ g.symm ↔ x ∘ g = z := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  have hy : (y ∘ g) ∘ g.symm = y := by funext i; simp
  simpa [Matrix.mul_apply,wires_apply, he,hy] using h

end

end QuantumSwitch.Paper.Lower.Coherent
