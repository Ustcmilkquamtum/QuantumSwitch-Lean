import Accuracy.Optimal.Shared.Link.Permutations

/-! # Insert the two group labels without a norm cost -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Link
open Lower Lower.Frame Precision

variable {k K : ℕ}

def insertGroup (k : ℕ) (c : Bit) : Matrix (Fin k × Data k) (Pair k) ℂ :=
  Matrix.of fun p r => if p = (r.1,c,r.2) then 1 else 0

theorem insert_iso (k : ℕ) (c : Bit) :
    (insertGroup k c)ᴴ * insertGroup k c = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [insertGroup,Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite star,
    Matrix.one_apply,-Prod.mk.injEq]
  grind

theorem insert_bound {c d : Bit} {t : ℝ} {H : CMatrix (Pair k)} (h : Bound (t^2) H) :
    Bound (t^2) (insertGroup k c * H * (insertGroup k d)ᴴ) := by
  have hx := (iso_bound (insert_iso k d)).adjoint (by norm_num)
  simpa only [one_mul,mul_one] using
    hx.comp (h.comp (iso_bound (insert_iso k c)) zero_le_one) (by positivity)

theorem insert_apply (c d : Bit) (H : CMatrix (Pair k)) (i j : Fin k) (a b : Bit)
    (x y : Fin k) :
    (insertGroup k c * H * (insertGroup k d)ᴴ) (i,a,x) (j,b,y) =
      if a = c ∧ b = d then H (i,x) (j,y) else 0 := by
  simp [insertGroup,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    apply_ite star,ite_mul,mul_ite,ite_and,Finset.sum_ite_irrel]
  grind

def coeffs (G : Geometry k) (O : Angles k K) (a : Tag K) (c d : Bit)
    (i j : Fin k) : CMatrix (Data k) :=
  Matrix.of fun p r => if p.1 = c ∧ r.1 = d then
    energy G O c d (i,j) a p.2 r.2 else 0

theorem coeff_bound {G : Geometry k} {O : Angles k K} {z : ℝ}
    (hG : Prior.Allowed O z G) (a : Tag K) {c d : Bit} (h : c ≠ d) :
    Bound ((z/k)^2) (Mixed.block (coeffs G O a c d)) ∧
    Bound ((z/k)^2) (Mixed.reverse (coeffs G O a c d)) := by
  obtain ⟨hp,hr⟩ := short_bound a hG h
  have h₁ : Mixed.block (coeffs G O a c d) = insertGroup k c *
      Mixed.block (short G O a c d) * (insertGroup k d)ᴴ := by
    ext ⟨i,b,x⟩ ⟨j,e,y⟩
    rw [insert_apply]
    rfl
  have h₂ : Mixed.reverse (coeffs G O a c d) = insertGroup k d *
      Mixed.reverse (short G O a c d) * (insertGroup k c)ᴴ := by
    ext ⟨i,b,x⟩ ⟨j,e,y⟩
    simp only [insert_apply,Mixed.reverse,coeffs,short,Matrix.of_apply,and_comm]
  rw [h₁,h₂]
  exact ⟨insert_bound hp,insert_bound hr⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Link
