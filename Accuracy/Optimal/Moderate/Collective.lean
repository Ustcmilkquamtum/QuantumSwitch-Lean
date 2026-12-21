import Accuracy.Optimal.Moderate.RestrictedBell
import Paper.Lower.Reverse.ShortRows

/-! # Collective estimates with an arbitrary additional system -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

section Block
variable {E I : Type} [Fintype E] [Fintype I] [DecidableEq I] [Nonempty I]

omit [Fintype E] [DecidableEq I] [Nonempty I] in
theorem on_block (B : Block E I) {P : CMatrix I} {v : E → ℂ} (h : B.act P v = v) (e : E) :
    P *ᵥ (v ∘ B.put e) = v ∘ B.put e := by
  funext i
  rw [← B.act_on,h]
  rfl

theorem lift_quadratic (B : Block E I) (M : CMatrix I) (v : E → ℂ) {a : ℝ}
    (h : ∀ e, (overlap (v ∘ B.put e) (M *ᵥ (v ∘ B.put e))).re ≤ a * weight (v ∘ B.put e)) :
    (overlap v (B.act M v)).re ≤ a * weight v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [overlap,weight,B.spread i,B.spread i,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [B.act_on]
  exact h e

end Block

variable {T D S G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype S] [DecidableEq S] [Fintype G] {n h : ℕ}

def row (e : Fin n ↪ S) (h : ℕ) : Module.End ℂ (Vec S T G) :=
  (ports e).act (rowCut T n h)

theorem row_projector (e : Fin n ↪ S) (h : ℕ) :
    Projector (row e h : Module.End ℂ (Vec S T G)) :=
  Block.projector _ (rowCut_adjoint _ _ _) (rowCut_square _ _ _)

def site (z : S) : Block ((S → T) × G) T where
  get x := x.1 z
  put x i := (Function.update x.1 z i,x.2)
  get_put x i := Function.update_self _ _ _
  put_get x := by simp
  put_put x i j := by simp

omit [Fintype S] [Fintype G] [Nonempty T] in
theorem paired_left (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)
    (M : CMatrix T) (v : Vec S T G) :
    (paired e hz).act (M ⊗ₖ (1 : CMatrix (Words n T))) v = (site z).act M v := by
  funext ⟨x,g⟩
  simp [Block.act_apply,paired,site,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← update_restrict e hz x a,overwrite_self]

omit [Nonempty T] in
theorem collective_score (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z) (v : Vec S T G) :
    (overlap v ((paired e hz).act (Γ T n) v)).re =
      ∑ i, weight (link z (e i) v) := by
  rw [paired_collective,overlap_sum_right,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(link_projector (hz i).symm).expectation,Complex.ofReal_re]

theorem restricted_links (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)
    {K : Matrix T D ℂ} (hk : Kᴴ * K = 1) (hh : 0 < h) (v : Vec S T G)
    (hv : row e h v = v) (he : (site z).act (K * Kᴴ) v = v) :
    ∑ i, weight (link z (e i) v) ≤
      (((Fintype.card D : ℝ) + h) / Fintype.card T) * weight v := by
  rw [← collective_score e hz]
  apply lift_quadratic
  intro x
  apply restricted_bell hk hh
  · apply on_block (paired e hz)
    rw [paired_id]
    exact hv
  · apply on_block (paired e hz)
    rw [paired_left]
    exact he

theorem capped_links (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)
    (hh : 0 < h) (v : Vec S T G) (hv : row e h v = v) :
    ∑ i, weight (link z (e i) v) ≤
      (((Fintype.card T : ℝ) + h) / Fintype.card T) * weight v := by
  refine restricted_links e hz (K := 1) (by simp) hh v hv ?_
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Block.act_one]

end QuantumSwitch.Accuracy.Optimal.Moderate
