import Paper.Lower.Reverse.Projection
import Paper.Lower.Reverse.Cells

/-!
# Bell projectors on two distinguished coordinates
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {S T G : Type} [DecidableEq S] [DecidableEq T] [Fintype T]
  {i j k l : S}

/-- The projection onto the normalized vector ∑ₐ |a,a⟩ / √d. -/
def link (i j : S) : Module.End ℂ (Vec S T G) :=
  (Fintype.card T : ℂ)⁻¹ • ∑ a, ∑ b,
    (cell (G := G) i a b).comp (cell j a b)

theorem link_eq (i j : S) (v : Vec S T G) :
    link i j v = (Fintype.card T : ℂ)⁻¹ •
      ∑ a, ∑ b, cell i a b (cell j a b v) := by
  simp only [link, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem link_symm (h : i ≠ j) (v : Vec S T G) : link i j v = link j i v := by
  simp only [link_eq, cell_comm h]

theorem link_cell (hi : i ≠ k) (hj : j ≠ k) (a b : T) (v : Vec S T G) :
    link i j (cell k a b v) = cell k a b (link i j v) := by
  simp only [link_eq, map_smul, map_sum, cell_comm hj, cell_comm hi]

theorem link_comm (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (v : Vec S T G) : link i j (link k l v) = link k l (link i j v) := by
  rw [link_eq k l, link_eq k l]
  simp only [map_smul, map_sum, link_cell hik hjk, link_cell hil hjl]

theorem link_apply (h : i ≠ j) (v : Vec S T G) (x : S → T) (g : G) :
    link i j v (x,g) = if x i = x j then (Fintype.card T : ℂ)⁻¹ *
      ∑ a, v (update (update x i a) j a,g) else 0 := by
  rw [link_eq]
  simp [Finset.sum_apply, cell_apply, h.symm, eq_comm (a := x j)]

theorem link_diag (h : i ≠ j) (v : Vec S T G) (x : S → T) (g : G) (t : T) :
    link i j v (update (update x i t) j t,g) =
      (Fintype.card T : ℂ)⁻¹ * ∑ a, v (update (update x i a) j a,g) := by
  rw [link_apply h]
  simp [h, update_comm h.symm]

theorem link_square (h : i ≠ j) (v : Vec S T G) :
    link i j (link i j v) = link i j v := by
  funext ⟨x,g⟩
  rw [link_apply h, link_apply h v]
  simp only [link_diag h]
  have : Nonempty T := ⟨x i⟩
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul, hd]

variable [Fintype S] [Fintype G]

theorem link_adjoint (h : i ≠ j) (u v : Vec S T G) :
    overlap u (link i j v) = overlap (link i j u) v := by
  simp only [link_eq, overlap_smul_left, overlap_smul_right, overlap_sum_right,
    overlap_sum_left, map_inv₀, map_natCast, cell_adjoint, cell_comm h.symm]
  rw [Finset.sum_comm]

theorem link_projector (h : i ≠ j) :
    Projector (link i j : Module.End ℂ (Vec S T G)) :=
  ⟨link_adjoint h, link_square h⟩

end

end QuantumSwitch.Paper.Lower.Reverse
