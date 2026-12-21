import Accuracy.Optimal.Shared.ColumnKernel

/-! # First-moment interpolation on a fixed set of released sites -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
open Lower Moments

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] {n : ℕ}

theorem moveSum_fixes {h : ℕ} (v : T → ℂ) (M : CMatrix D) (ξ : Sectors n T D → ℂ)
    (hξ : cap T D n h *ᵥ ξ = ξ) (i : T) :
    cap T D n (h+1) *ᵥ moveSum n v M i *ᵥ ξ = moveSum n v M i *ᵥ ξ := by
  rw [← hξ,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,moveSum_cap,Matrix.mulVec_mulVec]

theorem column_fixes {h : ℕ} (v : T → ℂ) (M : CMatrix D) (ξ : Sectors n T D → ℂ)
    (hξ : cap T D n h *ᵥ ξ = ξ) :
    ((1 : CMatrix T) ⊗ₖ cap T D n (h+1)) *ᵥ Column.column (moveSum n v M) ξ =
      Column.column (moveSum n v M) ξ := by
  funext ⟨i,p⟩
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,
    Column.column] using congrFun (moveSum_fixes v M ξ hξ i) p

theorem interp [Nonempty T] {h m : ℕ} {v : T → ℂ} (hv : weight v = 1)
    {M : CMatrix D} (hm : M*M=0) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (hle : ‖M‖^2 * (Fintype.card T + (h:ℝ) + m) ≤ d) (ξ : Sectors n T D → ℂ)
    (hξ : cap T D n h *ᵥ ξ = ξ) :
    Column.mass (moveSum n v M) 1 ξ ≤ (r + m*d)*weight ξ +
      Column.mass (moveSum n v M) (m+1) ξ / r^m := by
  refine Column.first_le _ hd hr (moveSum_commute n v hm)
    (fun t x => cap T D n (h+t) *ᵥ x = x) ?_ ?_ ξ hξ
  · intro t _ x hx
    exact moveSum_fixes v M x hx
  · intro t ht x hx
    refine le_trans (kernel_energy (Nat.succ_pos _) hv M _ (column_fixes v M x hx))
      (mul_le_mul_of_nonneg_right (le_trans ?_ hle) (weight_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    push_cast
    have : (t : ℝ) + 1 ≤ m := by exact_mod_cast ht
    linarith only [this]

end QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
