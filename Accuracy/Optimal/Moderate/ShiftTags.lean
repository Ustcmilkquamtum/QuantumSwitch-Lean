import Accuracy.Optimal.Moderate.Stable

/-! # An insertion consumes an unused record and creates a used record -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

def flipAt (t : Fin n) (e f : Colour) : Perm (Pattern n) where
  toFun c := update c t (swap e f (c t))
  invFun c := update c t (swap e f (c t))
  left_inv c := by simp
  right_inv c := by simp

theorem flipAt_self (t : Fin n) (e f : Colour) (c : Pattern n) :
    flipAt t e f c t = swap e f (c t) := update_self _ _ _

theorem flipAt_src (t : Fin n) (e f : Colour) (c : Pattern n) :
    flipAt t e f c t = e ↔ c t = f := by
  rw [flipAt_self]
  exact ⟨fun h => (swap e f).injective (h.trans (swap_apply_right e f).symm),
    fun h => by rw [h,swap_apply_right]⟩

theorem flipAt_eq {e f : Colour} {c : Pattern n} (h : c t = f) :
    flipAt t e f c = update c t e := by
  change update c t (swap e f (c t)) = _
  rw [h,swap_apply_right]

theorem flipped_update (t : Fin n) (e f : Colour) {c : Pattern n} (h : c t = f) :
    update (flipAt t e f c) t f = c := by
  rw [flipAt_eq h,update_idem,← h,update_eq_self]

theorem Stable.after_move (hv : Stable a r v) (hb : b ≠ a)
    (d j : Bit) (dir : Bool) (t : Fin n) {w : Dense k n G}
    (hw : ∀ c, cloud c w =
      if c t = live b d then
        (8 * k : ℂ) • bellMove dir t (cloud (update c t (live a j)) v)
      else 0) : Stable a r w := by
  intro c i
  rw [hw]
  split
  next he =>
    have ht : t ∉ bandAt c a i := by
      rw [mem_bandAt,he]
      simp [live,hb]
    have hle : bandAt c a i ⊆ bandAt (update c t (live a j)) a i := by
      intro s hs
      have hne : s ≠ t := fun h => ht (h ▸ hs)
      rw [mem_bandAt,update_of_ne hne]
      exact (mem_bandAt _ _ _ _).mp hs
    rw [map_smul,bellMove_shrink dir hle ht (hv _ i)]
  next => rw [map_zero]

def retreat (D : Letter) (t : Fin n) (u : Dense k n G) :=
  render fun c => if c t = live 0 D.src then
      (8 * k : ℂ) • bellMove (!D.adj) t (cloud (update c t (live 1 D.dst)) u)
    else 0

theorem cloud_retreat (c : Pattern n) (D : Letter) (t : Fin n) (u : Dense k n G) :
    cloud c (retreat D t u) =
      if c t = live 0 D.src then
        (8 * k : ℂ) • bellMove (!D.adj) t (cloud (update c t (live 1 D.dst)) u)
      else 0 := by rw [retreat,cloud_render]

theorem Stable.retreat (hu : Stable 1 r u) (D : Letter) (t : Fin n) :
    Stable 1 r (Moderate.retreat D t u) :=
  hu.after_move (show (0 : Bit) ≠ 1 by decide) D.src D.dst (!D.adj) t
    (fun c => cloud_retreat c D t u)

theorem Stable.imprint [NeZero k] (hv : Stable 0 r v) (D : Letter) (t : Fin n) :
    Stable 0 r (Moderate.imprint D t v) :=
  hv.after_move (show (1 : Bit) ≠ 0 by decide) D.dst D.src D.adj t
    (fun c => cloud_imprint c D t v)

theorem Stable.inked [NeZero k] (hv : Stable 0 r v) (D : Letter) :
    Stable 0 r (push (D.inked X Y) v) := by
  rw [push_inked]
  exact stable_sum _ (fun t _ => hv.imprint D t)


end QuantumSwitch.Accuracy.Optimal.Moderate
