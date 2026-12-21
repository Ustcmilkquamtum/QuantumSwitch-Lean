import Accuracy.Optimal.Moderate.BankPull
import Accuracy.Optimal.Moderate.BankLabels

/-! # Quadratic forms on the live private memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


open scoped MatrixOrder ComplexOrder
variable [Fintype A] [Fintype B]

theorem stageX_mono [Fintype G] (t : Fin n) {M N : CMatrix (Fin k × A)}
    (h : M ≤ N) (u : Table n k (A × G)) :
    (overlap u (stageX t M u)).re ≤ (overlap u (stageX t N u)).re := by
  rw [spot_overlap t,spot_overlap t u (stageX t N u)]
  simp only [Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun z _ => ?_
  let v := fun a : Fin k × A => u (fill t (a.1,b) j,a.2,z)
  have e : 0 ≤ (overlap v ((N-M) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec,overlap_sub_right,Complex.sub_re,sub_nonneg] at e
  unfold spot
  rw [stageX_fibre,stageX_fibre]
  exact e

def energy (t : Fin n) (N : CMatrix A) (u : Batch C A) : ℝ :=
  (overlap u (stageX t ((1 : CMatrix (Fin k)) ⊗ₖ N) u)).re

theorem energy_at (t s : Fin n) (N : CMatrix A) (u : Batch C A) :
    energy t N u = energy s N u := by
  have he : stageX t ((1 : CMatrix (Fin k)) ⊗ₖ N) u =
      stageX s ((1 : CMatrix (Fin k)) ⊗ₖ N) u := by
    funext ⟨x,a,z⟩
    change entry (stageX _ _ _) x a z = entry (stageX _ _ _) x a z
    rw [memory_entry,memory_entry]
  rw [energy,energy,he]

theorem energy_mono (t : Fin n) {M N : CMatrix A} (h : M ≤ N) (u : Batch C A) :
    energy t M u ≤ energy t N u := stageX_mono _ (right_mono zero_le_one h) _

theorem energy_scalar [DecidableEq A] (t : Fin n) (a : ℝ) (u : Batch C A) :
    energy t (a • 1) u = a * weight u := by
  have h : a • (1 : CMatrix A) = (a : ℂ) • (1 : CMatrix A) := by
    ext
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [energy,h,kronecker_smul,one_kronecker_one,stageX_matrix_smul,stageX_one,
    overlap_smul_right,overlap_self,← Complex.ofReal_mul,Complex.ofReal_re]

variable [DecidableEq A]

theorem energy_factor (t : Fin n) {N : CMatrix A} (hn : 0 ≤ N) (u : Batch C A) :
    energy t N u = weight (stageX t ((1 : CMatrix (Fin k)) ⊗ₖ CFC.sqrt N) u) := by
  let P := (1 : CMatrix (Fin k)) ⊗ₖ CFC.sqrt N
  have h : Pᴴ * P = (1 : CMatrix (Fin k)) ⊗ₖ N := by
    unfold P
    rw [Matrix.conjTranspose_kronecker,conjTranspose_one,
      show (CFC.sqrt N)ᴴ = _ from (CFC.sqrt_nonneg N).posSemidef.isHermitian,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,CFC.sqrt_mul_sqrt_self _ hn]
  unfold energy
  rw [← h,← stageX_comp,stageX_adjoint,conjTranspose_conjTranspose,overlap_self,
    Complex.ofReal_re]

variable [NeZero k]

theorem read_energy (i s : Fin n) {N : CMatrix A} (hn : 0 ≤ N) (D : Geometry k)
    {u : Batch C A} (hu : Vacant s u) :
    ∑ f, energy i N (readSlot C s D f u) = energy i N u := by
  have h : Vacant s (stageX s ((1 : CMatrix (Fin k)) ⊗ₖ CFC.sqrt N) u) := by
    intro x hx a
    rw [memory_entry]
    exact Finset.sum_eq_zero fun j _ => by rw [hu _ hx,smul_zero]
  simp only [energy_at i s,energy_factor _ hn,readSlot_memory s,readSlot_sum,h.readMass]

end QuantumSwitch.Accuracy.Optimal.Moderate
