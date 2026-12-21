import Accuracy.Optimal.Moderate.SymAppend

/-!
# Permutations of the released coordinates

The same words carry both lists.  A permutation on the second coordinates
alone acts trivially on the first coordinates and on the spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv Function

variable {n k : ℕ} {G : Type}

abbrev Pairs (n k : ℕ) := Words n (Pair k)
abbrev Sheets (n k : ℕ) (G : Type) := Pairs n k × G
abbrev Table (n k : ℕ) (G : Type) := Sheets n k G → ℂ

def shuffle (whole : Bool) (g : Perm (Fin n)) (x : Pairs n k) : Pairs n k :=
  fun i => (if whole then (x (g i)).1 else (x i).1,(x (g i)).2)

@[simp] theorem shuffle_one (whole : Bool) (x : Pairs n k) :
    shuffle whole 1 x = x := by
  funext i
  simp [shuffle]

theorem shuffle_mul (whole : Bool) (g h : Perm (Fin n)) (x : Pairs n k) :
    shuffle whole (g*h) x = shuffle whole h (shuffle whole g x) := by
  funext i
  cases whole <;> simp [shuffle]

def shuf (whole : Bool) (g : Perm (Fin n)) : Pairs n k ≃ Pairs n k where
  toFun := shuffle whole g
  invFun := shuffle whole g⁻¹
  left_inv x := by rw [← shuffle_mul,mul_inv_cancel,shuffle_one]
  right_inv x := by rw [← shuffle_mul,inv_mul_cancel,shuffle_one]

def action (whole : Bool) (g : Perm (Fin n)) : Sheets n k G ≃ Sheets n k G :=
  Equiv.prodCongr (shuf whole g) (Equiv.refl G)

variable [Fintype G] [DecidableEq G]

def shufRep (n k : ℕ) (G : Type) [Fintype G] [DecidableEq G] (whole : Bool) :
    Perm (Fin n) →* CMatrix (Sheets n k G) where
  toFun g := Matrix.of (fun x y => if action whole g x = y then 1 else 0)
  map_one' := by
    ext ⟨x,z⟩ y
    simp [action,shuf,Matrix.one_apply]
  map_mul' g h := by
    ext ⟨x,z⟩ y
    simp only [Matrix.of_apply,Matrix.mul_apply,ite_mul,zero_mul,one_mul]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
    change (if (shuffle whole (g*h) x,z) = y then (1 : ℂ) else 0) =
      if (shuffle whole h (shuffle whole g x),z) = y then 1 else 0
    rw [shuffle_mul]

theorem shuf_unitary (n k : ℕ) (G : Type) [Fintype G] [DecidableEq G] (whole : Bool) :
    UnitaryRep (shufRep n k G whole) := by
  intro g
  ext x y
  change star (if action whole g y = x then (1 : ℂ) else 0) =
    if (action whole g).symm x = y then 1 else 0
  by_cases h : action whole g y = x
  · subst x
    simp
  · simp [h,Equiv.symm_apply_eq,Ne.symm h]

theorem shuf_eval (whole : Bool) (g : Perm (Fin n)) (u : Table n k G) (x : Pairs n k)
    (z : G) :
    (shufRep n k G whole g *ᵥ u) (x,z) = u (shuffle whole g x,z) := by
  change (∑ y, (if action whole g (x,z) = y then (1 : ℂ) else 0) * u y) = _
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

def averaging (whole : Bool) (I : Finset (Fin n)) (u : Table n k G) : Table n k G :=
  subsetSym (shufRep n k G whole) I *ᵥ u

theorem avg_eval (whole : Bool) (I : Finset (Fin n)) (u : Table n k G) (x : Pairs n k)
    (z : G) :
    averaging whole I u (x,z) = (Fintype.card (Perm I) : ℂ)⁻¹ *
      ∑ g : Perm I, u (shuffle whole (Perm.ofSubtype g) x,z) := by
  simp only [averaging,subsetSym,smul_mulVec,sum_mulVec,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,shuf_eval]

theorem avg_absorb (whole : Bool) {I J : Finset (Fin n)} (h : I ⊆ J) (u : Table n k G) :
    averaging whole J (averaging whole I u) = averaging whole J u := by
  rw [averaging,averaging,mulVec_mulVec,sym_absorb (shuf_unitary _ _ _ _) h]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
