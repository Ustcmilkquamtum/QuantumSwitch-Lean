import Accuracy.Optimal.Moderate.PaintCharge
import Accuracy.Optimal.Moderate.PortMass

/-! # Averaging the directional bound on a selected list -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


open scoped MatrixOrder ComplexOrder
open Gaussian

variable [Fintype A] [NeZero k] {h : ℕ}

def xLoss {T : Type} [Fintype T] [DecidableEq T] [Fintype G]
    (I : Finset (Fin n)) (h : ℕ) (v : Wave n T G) :=
  weight (v - row (xs I) h v)

def rowFactor (k h : ℕ) := symDimension k h * Real.exp (-(1/8)*h)

theorem row_charge (F : RowRule (Fin k) n) (hh : 0 < h) (I : Finset (Fin n))
    (u : Batch C A) :
    xLoss I (h-1) (wire C A u) ≤ rowFactor k h *
      ∑ j, F.weight j * weight (paint I (tint (F.sample j)) u) := by
  have hc : I.card ≤ n := by simpa using I.card_le_univ
  have hp := F.row_bound hc hh (θ := 1/8) (by norm_num)
  let v := wire C A u
  let E : Paper.Lower.Reverse.Block _ (Words I.card (Fin k)) :=
    ports (G := Rest C A) (xs I)
  have he := block_monotone E hp v
  rw [E.act_sub,E.act_one,overlap_sub_right,overlap_self,Complex.sub_re,Complex.ofReal_re,
    (E.projector (rowCut_adjoint _ _ _) (rowCut_square _ _ _)).expectation,
    Complex.ofReal_re,block_scale,overlap_smul_right,E.act_sum,overlap_sum_right,
    Complex.re_ofReal_mul,Complex.re_sum,Fintype.card_fin] at he
  have hf := (E.projector (rowCut_adjoint (Fin k) I.card (h-1))
    (rowCut_square (Fin k) I.card (h-1))).losses v
  rw [← hf,add_sub_cancel_left] at he
  refine he.trans_eq (congrArg ((rowFactor k h) * ·) (Finset.sum_congr rfl fun j _ => ?_))
  rw [block_scale,overlap_smul_right,Complex.re_ofReal_mul]
  exact congrArg (F.weight j * ·) (paint_charge I (F.sample j) u)

end QuantumSwitch.Accuracy.Optimal.Moderate
