import Accuracy.Optimal.Moments.Terms
import Accuracy.Optimal.Moments.Row

/-! # The two improved costs at the exposed ends -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Slot
variable (S : Slot k X Y) (C : Couple k H)

theorem visible_hit (c e : Bit) (i j : Fin k) :
    S.visible c e i j * S.pre = S.hit (c,i) (e,j) := by
  ext ⟨r,w⟩ x
  rw [S.hit_eq]
  simp [visible,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,record]

theorem crossD_hit (c e : Bit) :
    S.crossD C c e * spect H S.pre =
      spect H (S.hitRow c e) * (C.side false).column X c e := by
  rw [crossD,link_right]
  simp_rw [S.visible_hit]
  ext ⟨y,v⟩ ⟨x,w⟩
  simp [link,Matrix.sum_apply,Matrix.mul_apply,spect,WordAct.column,liftOp,
    Matrix.one_apply,Fintype.sum_prod_type,hitRow,ite_mul,mul_ite,WordAct.band]

theorem crossD_pull (c e : Bit) :
    (spect H S.pre)ᴴ * S.crossD C c e * spect H S.pre =
      spect H (S.pullRow c e) * (C.side false).column X c e := by
  rw [Matrix.mul_assoc,crossD_hit,spect_dag,← Matrix.mul_assoc,
    ← spect_mul (X := twice k X) (Y := S.FrontReg) (Z := X)]
  rfl

variable {S} {A z : ℝ} (hl : 1 ≤ ℓ) (hloc : S.Local A z)

include hloc in
theorem hit_cost (c e : Bit) (ha : 0 ≤ A) :
    Product (C.alphabet hl) 1 (Real.sqrt (A/k)*price k ℓ c e) (X := X) (Y := S.FrontReg)
      (S.crossD C c e * spect H S.pre) := by
  rw [crossD_hit]
  exact (Product.single (X := twice k X) (Y := S.FrontReg) _ (Real.sqrt_nonneg (A/k))
    (by rw [Real.sq_sqrt (by positivity)]; exact hloc.row c e)).mul (C.colProduct hl X c e)

include hloc in
theorem pull_cost {c e : Bit} (h : c ≠ e) :
    Product (C.alphabet hl) (X := X) (Y := X) 1 (Real.sqrt ((A*z)^2/k)*price k ℓ c e)
      ((spect H S.pre)ᴴ * S.crossD C c e * spect H S.pre) := by
  rw [crossD_pull]
  exact (Product.single (X := twice k X) (Y := X) _ (Real.sqrt_nonneg ((A*z)^2/k))
    (by rw [Real.sq_sqrt (by positivity)]; exact hloc.pull h)).mul (C.colProduct hl X c e)

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
