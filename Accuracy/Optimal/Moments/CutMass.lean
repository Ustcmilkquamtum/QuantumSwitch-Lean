import Accuracy.Optimal.Moments.Extract
import Accuracy.Optimal.Moments.Intertwine

/-! # Conditional column moments on every selected set -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker ComplexConjugate

variable {k n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def basic (n : ℕ) (X : Type) [DecidableEq X] (c e : Bit) (p : Fin k × Fin k) :
    CMatrix (Words n (Data k) × X) := letters n X (Matrix.single (c,p.1) (e,p.2) (1:ℂ))

namespace Axes
variable (u : Axes k) (s : Finset (Fin n))

def readCut (X : Type) [DecidableEq X] := appendId (u.cut s) X

theorem cut_generator {c e : Bit} (h : c ≠ e) (p : Fin k × Fin k) :
    u.cut s * collectiveOp n (u.unitOp (c,p.1) (e,p.2)) =
      basic s.card (Other k s) c e p * u.cut s := by
  let B := Matrix.single (c,p.1) (e,p.2) (1:ℂ)
  have he : B * B = 0 := by
    ext i j
    simp [B,Matrix.mul_apply,Matrix.single_apply,ite_and,Ne.symm h]
  have hu : u.place B * u.place B = 0 := by rw [place_mul,he]; simp [place]
  apply ((Flow.shear (u.place B) hu).tensorPower n).intertwine
    (((Flow.shear B he).tensorPower s.card).tensor_right (Other k s))
  intro z
  simpa only [represent_add,represent_one,place_scale] using u.cut_intertwine s (1+z • B)

theorem readCut_transfer {c e : Bit} (h : c ≠ e) (p : Fin k × Fin k) :
    u.readCut s X * u.transfer n X c e p =
      basic s.card (Other k s × X) c e p * u.readCut s X :=
  appendId_move (u.cut_generator s h p)

theorem readCut_tilt (v : Tape k n × X → ℂ) (a : ℝ) :
    (∑ s : Finset (Fin n), a^s.card * weight (u.readCut s X *ᵥ v)) =
      energy (power n ((a:ℂ) • u.select + (1-u.select)) ⊗ₖ (1 : CMatrix X)) v := by
  have ht : power n ((a:ℂ) • u.select + (1-u.select)) ⊗ₖ (1 : CMatrix X) =
      ∑ s : Finset (Fin n), (a:ℂ)^s.card • ((u.readCut s X)ᴴ * u.readCut s X) := by
    rw [← cut_total]
    simp only [readCut,appendId_gram]
    ext
    simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Finset.sum_mul,mul_assoc]
  rw [ht,energy,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_mulVec,overlap_smul_right,← Matrix.mulVec_mulVec,
    adjoint_pair (u.readCut t X)ᴴ,Matrix.conjTranspose_conjTranspose,overlap_self,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem readCut_total (v : Tape k n × X → ℂ) :
    ∑ s : Finset (Fin n), weight (u.readCut s X *ᵥ v) = weight v := by
  simpa [show u.select + (1-u.select) = 1 by abel,power_one,energy_one] using u.readCut_tilt v 1

theorem mass_split {c e : Bit} (h : c ≠ e) (m : ℕ) (v : Tape k n × X → ℂ) :
    Column.mass (u.transfer n X c e) m v =
      ∑ s : Finset (Fin n), Column.mass (basic (k := k) s.card (Other k s × X) c e)
        m (u.readCut s X *ᵥ v) := by
  induction m generalizing v with
  | zero => exact (u.readCut_total v).symm
  | succ m ih =>
    rw [Column.mass_succ]
    simp_rw [ih]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Column.mass_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_mulVec,readCut_transfer _ _ h,Matrix.mulVec_mulVec]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
