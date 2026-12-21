import Accuracy.Optimal.Precision.Updated

/-!
# Lifting one cell's update and its potential to all registers
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Joint

variable {I T U Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  (X : I → T → Register) (s : I → T) (V : (i : I) → (a : T) → CMatrix (X i a))

abbrev allForm := form (X := rooms X s) (vals X s V)

theorem local_total (i : I) (a : Ω → T) (M : (o : Ω) → Matrix (X i (a o)) (U × X i (s i)) ℂ)
    (f : Ω → ℝ) :
    ∑ o, f o • Iso.back (localMap X s i (a o) (M o)) (allForm X (Function.update s i (a o)) V) =
      Iso.perm ((∑ o, f o • Iso.back (M o) (V i (a o))) ⊗ₖ
        other (X := rooms X s) (vals X s V) i) (flat X s i U) (flat X s i U) := by
  simp only [allForm,localMap_back]
  ext x y
  simp [Iso.perm,Matrix.sum_apply,Finset.sum_mul,mul_assoc]

theorem local_eq (i : I) (a : Ω → T) (M : (o : Ω) → Matrix (X i (a o)) (U × X i (s i)) ℂ)
    {A : CMatrix U}
    (h : ∑ o, Iso.back (M o) (V i (a o)) = A ⊗ₖ V i (s i)) :
    ∑ o, Iso.back (localMap X s i (a o) (M o)) (allForm X (Function.update s i (a o)) V) =
      A ⊗ₖ allForm X s V := by
  have ht := local_total X s V i a M (fun _ => 1)
  simp only [one_smul,h] at ht
  exact ht.trans (flat_form X s V i A).symm

theorem local_le [Fintype U] (i : I) (a : Ω → T)
    (M : (o : Ω) → Matrix (X i (a o)) (U × X i (s i)) ℂ)
    (f : Ω → ℝ) {A : CMatrix U} (hp : ∀ j, 0 ≤ V j (s j))
    (h : ∑ o, f o • Iso.back (M o) (V i (a o)) ≤ A ⊗ₖ V i (s i)) :
    ∑ o, f o • Iso.back (localMap X s i (a o) (M o)) (allForm X (Function.update s i (a o)) V) ≤
      A ⊗ₖ allForm X s V := by
  have ho : 0 ≤ other (X := rooms X s) (vals X s V) i :=
    (compare (I := {j // j ≠ i}) (X := fun j => X j.val (s j.val))
      (A := fun j => V j.val (s j.val)) (B := fun j => V j.val (s j.val))
      (fun j => hp j.val) (fun _ => le_rfl)).1
  rw [local_total,allForm,flat_form _ _ _ i]
  exact Iso.perm_mono _ (Iso.right_mono h ho)

theorem local_complete (i : I) (a : Ω → T) (M : (o : Ω) → Matrix (X i (a o)) (U × X i (s i)) ℂ)
    {A : CMatrix U} (h : ∑ o, (M o)ᴴ * M o = A ⊗ₖ (1 : CMatrix (X i (s i)))) :
    ∑ o, (localMap X s i (a o) (M o))ᴴ * localMap X s i (a o) (M o) =
      A ⊗ₖ (1 : CMatrix (All (rooms X s))) := by
  let W (j : I) (x : T) := (1 : CMatrix (X j x))
  have he (u : I → T) : allForm X u W = 1 := form_one _
  have ht := local_eq X s W i a M (A := A) (by simpa [W,Iso.back] using h)
  simpa only [he,Iso.back,Matrix.mul_one] using ht

end Joint

end QuantumSwitch.Accuracy.Optimal.Precision
