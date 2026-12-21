import Accuracy.Optimal.Moderate.Collective

/-! # Projecting either side of a Bell link and accounting for the omitted rows -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {S T D G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
    {n h : ℕ} {i j l : S}

omit [DecidableEq T] in
theorem site_apply (i : S) (M : CMatrix T) (v : Vec S T G) (x : S → T) (g : G) :
    (site i).act M v (x,g) = ∑ a, M (x i) a * v (update x i a,g) := rfl

omit [DecidableEq T] in
theorem site_other (h : i ≠ j) (M N : CMatrix T) (v : Vec S T G) :
    (site i).act M ((site j).act N v) = (site j).act N ((site i).act M v) := by
  funext ⟨x,g⟩
  simp only [site_apply,update_of_ne h,update_of_ne h.symm,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [update_comm h,mul_left_comm]

theorem site_cell (hij : i ≠ j) (M : CMatrix T) (a b : T) (v : Vec S T G) :
    (site i).act M (cell j a b v) = cell j a b ((site i).act M v) := by
  funext ⟨x,g⟩
  by_cases h : x j = a <;> simp [site_apply,cell_apply,h,hij,hij.symm,update_comm hij]

theorem site_link (hij : i ≠ j) (hil : i ≠ l) (M : CMatrix T) (v : Vec S T G) :
    (site i).act M (link j l v) = link j l ((site i).act M v) := by
  simp only [link_eq,map_smul,map_sum,site_cell hij,site_cell hil]

theorem slide (hij : i ≠ j) (M : CMatrix T) (v : Vec S T G) :
    link i j ((site j).act M v) = link i j ((site i).act Mᵀ v) := by
  funext ⟨x,g⟩
  rw [link_apply hij,link_apply hij]
  simp only [site_apply,update_self,update_of_ne hij,update_idem,Matrix.transpose_apply]
  congr 2
  rw [Finset.sum_comm]
  simp only [update_comm hij.symm,update_idem]

theorem row_site (e : Fin n ↪ S) (hz : ∀ t, e t ≠ i) (h : ℕ) (M : CMatrix T)
    (v : Vec S T G) :
    row e h ((site i).act M v) = (site i).act M (row e h v) := by
  funext ⟨x,g⟩
  simp only [row,Block.act_apply,ports,site,update_restrict e hz,overwrite_out e hz,
    overwrite_update e hz,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

variable [Fintype G] [Fintype S] [Nonempty T]
  [Fintype D] [DecidableEq D] [Nonempty D]

theorem link_estimate (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)
    {K : Matrix T D ℂ} (hk : Kᴴ * K = 1) (hh : 0 < h) (v : Vec S T G)
    (he : (site z).act (K * Kᴴ) v = v) :
    ∑ i, weight (link z (e i) v) ≤
      2 * ((((Fintype.card D : ℝ) + h) / Fintype.card T) * weight v +
        n * weight (v - row e h v)) := by
  let u := row e h v
  let w := v-u
  have hp : Projector (row e h : Module.End ℂ (Vec S T G)) := row_projector e h
  have hu : (site z).act (K * Kᴴ) u = u := by
    unfold u
    rw [← row_site e hz,he]
  have hm := (restricted_links e hz hk hh u (hp.square v) hu).trans
    (mul_le_mul_of_nonneg_left (hp.bound v) (by positivity))
  calc
    _ ≤ ∑ i, 2 * (weight (link z (e i) u) + weight w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hv : v = u + w := by unfold w; abel
      conv => lhs; rw [hv,map_add]
      exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ((link_projector (hz i).symm).bound w)) (by norm_num))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by norm_num)

end QuantumSwitch.Accuracy.Optimal.Moderate
