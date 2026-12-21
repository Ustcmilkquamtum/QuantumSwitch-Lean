import Accuracy.Optimal.Precision.Joint

/-!
# Replacing just one factor of the memory tensor product
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Joint

variable {I T : Type} [Fintype I] [DecidableEq I]
variable (X : I → T → Register) (s : I → T)

abbrev rooms := fun i => X i (s i)

def transport (i : I) {a b : T} (h : a = b) : X i a ≃ X i b :=
  Equiv.cast (congrArg (fun t => (X i t).basis) h)

def exchange (i : I) (a : T) :
    All (rooms X (Function.update s i a)) ≃ X i a × Rest (rooms X s) i :=
  (Equiv.piSplitAt i _).trans <| Equiv.prodCongr
    (transport X i (Function.update_self i a s))
    (Equiv.piCongrRight fun j : {j // j ≠ i} =>
      transport X j.val (Function.update_of_ne j.property _ _))

variable (V : (i : I) → (a : T) → CMatrix (X i a))

abbrev vals := fun i => V i (s i)

omit [Fintype I] [DecidableEq I] in
theorem transport_entry (i : I) {a b : T} (h : a = b) (x y : X i a) :
    V i b (transport X i h x) (transport X i h y) = V i a x y := by
  subst b
  rfl

theorem exchange_form (i : I) (a : T) :
    form (X := rooms X (Function.update s i a)) (vals X (Function.update s i a) V) =
      Iso.perm ((V i a) ⊗ₖ other (X := rooms X s) (vals X s V) i)
        (exchange X s i a) (exchange X s i a) := by
  ext x y
  rw [factor _ i]
  let t := Function.update s i a
  change V i (t i) (x i) (y i) *
      (∏ j : {j // j ≠ i}, V j.val (t j.val) (x j.val) (y j.val)) =
    V i a (transport X i (Function.update_self i a s) (x i))
      (transport X i (Function.update_self i a s) (y i)) *
      ∏ j : {j // j ≠ i}, V j.val (s j.val)
        (transport X j.val (Function.update_of_ne j.property a s) (x j.val))
        (transport X j.val (Function.update_of_ne j.property a s) (y j.val))
  simp only [transport_entry,t]

variable {U : Type}

def localMap (i : I) (a : T) (M : Matrix (X i a) (U × X i (s i)) ℂ) :
    Matrix (All (rooms X (Function.update s i a))) (U × All (rooms X s)) ℂ :=
  Iso.perm (M ⊗ₖ (1 : CMatrix (Rest (rooms X s) i)))
    (exchange X s i a) ((Equiv.prodCongr (Equiv.refl U) (Equiv.piSplitAt i _)).trans
      (Equiv.prodAssoc _ _ _).symm)

def flat (i : I) (U : Type) :
    U × All (rooms X s) ≃ (U × X i (s i)) × Rest (rooms X s) i :=
  (Equiv.prodCongr (Equiv.refl U) (Equiv.piSplitAt i _)).trans (Equiv.prodAssoc _ _ _).symm

theorem localMap_back (i : I) (a : T) (M : Matrix (X i a) (U × X i (s i)) ℂ) :
    Iso.back (localMap X s i a M)
        (form (X := rooms X (Function.update s i a)) (vals X (Function.update s i a) V)) =
      Iso.perm ((Iso.back M (V i a)) ⊗ₖ other (X := rooms X s) (vals X s V) i)
        (flat X s i U) (flat X s i U) := by
  rw [localMap, exchange_form, Iso.back_perm, Iso.back_kronecker]
  have h (B : CMatrix (Rest (rooms X s) i)) : Iso.back 1 B = B := by simp [Iso.back]
  rw [h]
  rfl

theorem flat_form (i : I) (A : CMatrix U) :
    A ⊗ₖ form (X := rooms X s) (vals X s V) =
      Iso.perm ((A ⊗ₖ V i (s i)) ⊗ₖ other (X := rooms X s) (vals X s V) i)
        (flat X s i U) (flat X s i U) := by
  rw [factor _ i]
  ext x y
  exact (mul_assoc _ _ _).symm

end Joint

end QuantumSwitch.Accuracy.Optimal.Precision
