import Accuracy.Optimal.Moments.LocalBell

/-! # The three terms produced by an ordinary query -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Slot

variable (S : Slot k X Y) (u : Axes k) (C : Couple k H)

def crossD (c e : Bit) : Op H S.FrontReg S.FrontReg :=
  link (S.visible c e) ((C.side false).band c e)

def crossC (c e : Bit) : Op H S.FrontReg S.FrontReg :=
  link (u.markStep S.Wire c e) ((C.side true).band c e)

def localTerm {H : Type} [DecidableEq H] (c e : Bit) : Op H S.FrontReg S.FrontReg := spect H (S.bell u c e)

@[simp] theorem crossD_adj (c e : Bit) : (S.crossD C c e)ᴴ = S.crossD C e c := by
  rw [crossD,link_dag]
  simp only [visible,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    d_adjoint,WordAct.band,WordAct.unit_adj,crossD]
  rfl

@[simp] theorem crossC_adj (c e : Bit) : (S.crossC u C c e)ᴴ = S.crossC u C e c := by
  rw [crossC,link_dag]
  simp only [Axes.markStep,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Axes.unitOp_adjoint,WordAct.band,WordAct.unit_adj,crossC]
  rfl

omit [Fintype H] in
@[simp] theorem localTerm_adj (c e : Bit) :
    (S.localTerm (H := H) u c e)ᴴ = S.localTerm u e c := by
  rw [localTerm,spect_dag,bell_adj,localTerm]

variable (hl : 1 ≤ ℓ)

theorem crossD_cost (c e : Bit) :
    Product (C.alphabet hl) 1 (price k ℓ c e) (S.crossD C c e) :=
  link_grid C hl false c e (X := S.Hidden) _ _ _ (S.socket_bound c)
    (S.socket_bound e) (S.visible_eq c e)

theorem crossC_cost (c e : Bit) :
    Product (C.alphabet hl) 1 (price k ℓ c e) (S.crossC u C c e) :=
  link_grid C hl true c e (X := S.WireReg) _ _ _ (u.port_bound c).tensor_right
    (u.port_bound e).tensor_right (u.mark_eq S.WireReg c e)

theorem localTerm_cost (c e : Bit) :
    Product (C.alphabet hl) 1 (k:ℝ) (S.localTerm u c e) :=
  (Product.single (A := C.alphabet hl) (X := S.FrontReg) (Y := S.FrontReg)
    _ (Nat.cast_nonneg k) (S.bell_bound u c e)).pad

theorem crossD_comm (c e : Bit) :
    Commute (spect H (u.markProj S.Wire)) (S.crossD C c e) := by
  unfold Commute SemiconjBy
  rw [crossD,link_left,link_right]
  simp only [Axes.markProj,visible,← Matrix.mul_kronecker_mul,one_mul,mul_one]

theorem crossC_supported (c e : Bit) :
    Supported (spect H (u.markProj S.Wire)) (S.crossC u C c e) := by
  constructor
  · rw [crossC,link_left]; simp_rw [(u.mark_supported S.WireReg c e _ _).left]
  rw [crossC,link_right]; simp_rw [(u.mark_supported S.WireReg c e _ _).right]

theorem localTerm_supported (c e : Bit) :
    Supported (spect H (u.markProj S.Wire)) (S.localTerm (H := H) u c e) := by
  constructor
  · rw [localTerm,← spect_mul (X := S.FrontReg) (Y := S.FrontReg) (Z := S.FrontReg),
      (S.bell_supported u c e).left]
  rw [localTerm,← spect_mul (X := S.FrontReg) (Y := S.FrontReg) (Z := S.FrontReg),
    (S.bell_supported u c e).right]

theorem crossC_cancel {c e : Bit} (h : c ≠ e) (ht : S.Incoherent) :
    (spect H S.pre)ᴴ * S.crossC u C c e * spect H S.pre = 0 := by
  rw [spect_dag,crossC,link_left,link_right]
  simp only [S.test_pull u h ht,link,Matrix.zero_kronecker,Finset.sum_const_zero]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
