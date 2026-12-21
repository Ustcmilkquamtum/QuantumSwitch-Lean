import Accuracy.Optimal.Moments.ArrayForm

/-! # Linear interpolation inside each selected tensor power -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker

theorem unit_product {T : Type} [Fintype T] [DecidableEq T] (i j a b : T) :
    Matrix.single i j (1:ℂ) * Matrix.single a b 1 =
      if j = a then Matrix.single i b 1 else 0 := by
  by_cases h : j = a
  · subst a; simp
  ext
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,h]

variable {k n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {c e : Bit}
abbrev Sector (k n : ℕ) (X : Type) := Words n (Data k) × X

theorem basic_commute (h : c ≠ e) (p r : Fin k × Fin k) :
    Commute (basic n X c e p) (basic n X c e r) := by
  apply letters_commute
  unfold Commute SemiconjBy
  simp [Ne.symm h]

theorem basic_bracket (c e : Bit) (p r : Fin k × Fin k) :
    basic n X c e p * (basic n X c e r)ᴴ -
      (basic n X c e r)ᴴ * basic n X c e p =
    (if p.2 = r.2 then basic n X c c (p.1,r.1) else 0) -
    (if r.1 = p.1 then basic n X e e (r.2,p.2) else 0) := by
  simp only [basic,letters_adjoint,Matrix.conjTranspose_single,star_one,letters_lie,unit_product,
    map_sub,Prod.mk.injEq,true_and,apply_ite (letters n X),map_zero]

theorem basic_kernel (c e : Bit) (f : (Fin k × Fin k) × Sector k n X → ℂ) :
    overlap f (Column.kernel (basic n X c e) *ᵥ f) =
    (∑ j, ∑ i, ∑ a, overlap (fun x => f ((i,j),x)) (basic n X c c (i,a) *ᵥ
      fun x => f ((a,j),x))) -
    (∑ i, ∑ j, ∑ b, overlap (fun x => f ((i,j),x)) (basic n X e e (b,j) *ᵥ
      fun x => f ((i,b),x))) := by
  have hs (u v : Sector k n X → ℂ) (M : CMatrix (Sector k n X)) (p : Prop) [Decidable p] :
      overlap u ((if p then M else 0) *ᵥ v) = if p then overlap u (M *ᵥ v) else 0 := by
    split <;> simp [overlap]
  rw [Column.kernel_pair]
  simp only [Fintype.sum_prod_type,basic_bracket,Matrix.sub_mulVec,overlap_sub_right,
    hs,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

theorem basic_kernel_le [NeZero k] (c e : Bit)
    (f : (Fin k × Fin k) × Sector k n X → ℂ) :
    (overlap f (Column.kernel (basic n X c e) *ᵥ f)).re ≤
      (2*k + 2*(n:ℝ)) * weight f := by
  rw [basic_kernel,Complex.sub_re,sub_eq_add_neg,Complex.re_sum,Complex.re_sum,
    ← Finset.sum_neg_distrib]
  have hp : 2*(k:ℝ) + 2*n = (2*k+n) + n := by ring
  rw [hp,add_mul,weight_prod f,Fintype.sum_prod_type]
  apply add_le_add
  · rw [Finset.sum_comm (f := fun i j => weight (fun y => f ((i,j),y))),Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => basic_aligned c (fun i x => f ((i,j),x))
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => basic_reversed e (fun j x => f ((i,j),x))

theorem basic_first [NeZero k] (h : c ≠ e) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (v : Sector k n X → ℂ) :
    Column.mass (basic n X c e) 1 v ≤
      (r + m * (2*k + 2*(n:ℝ))) * weight v + Column.mass (basic n X c e) (m+1) v / r^m :=
  Column.first_le _ (by positivity) hr (basic_commute h) (fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => basic_kernel_le c e _) v trivial

end QuantumSwitch.Accuracy.Optimal.Moments
