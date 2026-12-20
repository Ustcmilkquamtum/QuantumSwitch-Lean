import Paper.Lower.Reverse.Block
import Paper.Lower.Reverse.Bell

/-!
# Block operators on an arbitrary ordered list of distinguished sites
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix
open scoped Kronecker

variable {S T I G : Type} (e : I ↪ S)

open Classical in
def overwrite (x : S → T) (y : I → T) (s : S) : T :=
  if h : ∃ i, e i = s then y h.choose else x s

@[simp] theorem overwrite_in (x : S → T) (y : I → T) (i : I) :
    overwrite e x y (e i) = y i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  unfold overwrite
  rw [dite_eq_left h, e.injective h.choose_spec]

theorem overwrite_out {s : S} (h : ∀ i, e i ≠ s) (x : S → T) (y : I → T) :
    overwrite e x y s = x s := by
  simp [overwrite,h]

@[simp] theorem overwrite_self (x : S → T) : overwrite e x (x ∘ e) = x := by
  funext s
  by_cases h : ∃ i, e i = s
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in, Function.comp_apply]
  · exact overwrite_out e (not_exists.mp h) _ _

@[simp] theorem overwrite_last (x : S → T) (a b : I → T) :
    overwrite e (overwrite e x a) b = overwrite e x b := by
  funext s
  simp only [overwrite]
  split <;> rfl

def ports : Block ((S → T) × G) (I → T) where
  get x := x.1 ∘ e
  put x a := (overwrite e x.1 a,x.2)
  get_put x a := by funext i; simp
  put_get x := by simp
  put_put x i j := by simp

variable [DecidableEq S] {z : S}

theorem overwrite_update (hz : ∀ i, e i ≠ z) (x : S → T) (a : I → T) (b : T) :
    overwrite e (update x z b) a = update (overwrite e x a) z b := by
  funext s
  by_cases h : s = z
  · subst s; rw [overwrite_out e hz, update_self, update_self]
  · rw [update_of_ne h]
    simp [overwrite, h]

theorem overwrite_selected [DecidableEq I] (x : S → T) (i : I) (b : T) :
    overwrite e x (update (x ∘ e) i b) = update x (e i) b := by
  funext s
  by_cases h : ∃ j, e j = s
  · obtain ⟨j,rfl⟩ := h
    by_cases hj : j = i <;> simp [hj]
  · rw [overwrite_out e (not_exists.mp h), update_of_ne (Ne.symm (not_exists.mp h i))]

theorem update_restrict (hz : ∀ i, e i ≠ z) (x : S → T) (b : T) :
    update x z b ∘ e = x ∘ e := by
  funext i
  simp [hz]

def paired (hz : ∀ i, e i ≠ z) : Block ((S → T) × G) (T × (I → T)) where
  get x := (x.1 z,x.1 ∘ e)
  put x a := (overwrite e (update x.1 z a.1) a.2,x.2)
  get_put x a := by
    apply Prod.ext
    · simp [overwrite_out e hz]
    · funext i; simp
  put_get x := by simp
  put_put x a b := by simp [overwrite_update e hz]

variable [DecidableEq T] [DecidableEq I] [Fintype I] [Fintype T]

theorem paired_id (hz : ∀ i, e i ≠ z) (M : CMatrix (I → T)) (v : Vec S T G) :
    (paired e hz).act ((1 : CMatrix T) ⊗ₖ M) v = (ports e).act M v := by
  funext ⟨x,g⟩
  simp [Block.act_apply, paired, ports, Fintype.sum_prod_type, Matrix.one_apply]

theorem ports_cell (hz : ∀ i, e i ≠ z) (M : CMatrix (I → T)) (a b : T) (v : Vec S T G) :
    (ports e).act M (cell z a b v) = cell z a b ((ports e).act M v) := by
  funext ⟨x,g⟩
  by_cases h : x z = a <;> simp [Block.act_apply, ports, cell_apply, overwrite_out e hz,
    overwrite_update e hz, update_restrict e hz, h]

theorem ports_link {u : S} (hu : ∀ i, e i ≠ u) (hz : ∀ i, e i ≠ z)
    (M : CMatrix (I → T)) (v : Vec S T G) :
    (ports e).act M (link u z v) = link u z ((ports e).act M v) := by
  simp only [link_eq, map_smul, map_sum, ports_cell e hu, ports_cell e hz]

end

end QuantumSwitch.Paper.Lower.Reverse
