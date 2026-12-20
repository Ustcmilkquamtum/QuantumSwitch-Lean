import QuantumSwitch.Young.Bell.Cosets
import QuantumSwitch.Young.Amplify

/-! # The induced action on a direct sum indexed by the vacant port -/

open Equiv Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ} {E F : Type} [Fintype E] [DecidableEq E]

abbrev Vacant (n : ℕ) (E : Type) := Fin (n+1) × E

theorem ext_embed [Fintype F] [DecidableEq F] {A B : Matrix F (Vacant n E) ℂ}
    (h : ∀ r, A * embed E r = B * embed E r) : A = B := by
  ext i ⟨r,j⟩
  rw [← mul_embed A,← mul_embed B, h]

variable (ρ : Perm (Fin n) →* Matrix E E ℂ)

def transported (g : Perm (Fin (n+1))) : Matrix (Vacant n E) (Vacant n E) ℂ :=
  Matrix.of fun a b => if a.1 = g b.1 then ρ (occupied g b.1) a.2 b.2 else 0

theorem transported_embed (g : Perm (Fin (n+1))) (r : Fin (n+1)) :
    transported ρ g * embed E r = embed E (g r) * ρ (occupied g r) := by
  ext ⟨a,i⟩ j
  rw [mul_embed,embed_mul]
  rfl

def induced : Perm (Fin (n+1)) →* Matrix (Vacant n E) (Vacant n E) ℂ where
  toFun := transported ρ
  map_one' := by
    apply ext_embed
    intro r
    rw [transported_embed,occupied_one,map_one,Matrix.mul_one,Matrix.one_mul,Perm.one_apply]
  map_mul' g h := by
    apply ext_embed
    intro r
    rw [transported_embed, Matrix.mul_assoc,transported_embed,← Matrix.mul_assoc,transported_embed,
      Matrix.mul_assoc,occupied_mul,map_mul, Perm.mul_apply]

theorem induced_embed (g : Perm (Fin (n+1))) (r : Fin (n+1)) :
    induced ρ g * embed E r = embed E (g r) * ρ (occupied g r) :=
  transported_embed _ _ _

theorem induced_last (g : Perm (Fin n)) :
    induced ρ (fixLast n g) * embed E (Fin.last n) = embed E (Fin.last n) * ρ g := by
  rw [induced_embed, fixLast_top, occupied_fix]

theorem induced_shift (r : Fin (n+1)) :
    induced ρ (shift r) * embed E (Fin.last n) = embed E r := by
  rw [induced_embed, shift_first,occupied_shift,map_one,Matrix.mul_one]

variable {ρ}

theorem induced_unitary (h : UnitaryRep ρ) : UnitaryRep (induced ρ) := by
  intro g
  ext ⟨r,x⟩ ⟨s,y⟩
  have he : s = g r ↔ r = g⁻¹ s := (g.symm_apply_eq.symm.trans eq_comm)
  change star (if s = g r then ρ (occupied g r) y x else 0) =
    if r = g⁻¹ s then ρ (occupied g⁻¹ s) x y else 0
  by_cases hs : s = g r
  · rw [ite_eq_left hs,ite_eq_left (he.mp hs)]
    subst s
    have hi : occupied g⁻¹ (g r) = (occupied g r)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← occupied_mul, inv_mul_cancel, occupied_one]
    rw [hi,← h]
    rfl
  rw [ite_eq_right hs,ite_eq_right (mt he.mpr hs),star_zero]

theorem induced_commute {A : Matrix E E ℂ} (ha : ∀ g, Commute A (ρ g))
    (g : Perm (Fin (n+1))) :
    Commute ((1 : Matrix (Fin (n+1)) _ ℂ) ⊗ₖ A) (induced ρ g) := by
  apply ext_embed
  intro r
  rw [Matrix.mul_assoc,induced_embed,← Matrix.mul_assoc,amplify_embed,
    Matrix.mul_assoc (induced ρ g), amplify_embed,← Matrix.mul_assoc (induced ρ g),
    induced_embed, Matrix.mul_assoc,Matrix.mul_assoc, (ha _).eq]

end QuantumSwitch.Young.Bell
