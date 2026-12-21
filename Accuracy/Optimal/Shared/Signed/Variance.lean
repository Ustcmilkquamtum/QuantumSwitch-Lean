import Accuracy.Optimal.Shared.Signed.Probe

/-! # The matrix Schwarz inequality for a Gaussian measurement -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Moments Gaussian

variable {T X : Type} [Fintype T] [Fintype X]
  {F G D : (T × T → ℂ) → CMatrix X} {A B K : CMatrix X}

omit [Fintype X] in
theorem expect_sub (h : Expect F A) (g : Expect G B) :
    Expect (fun x => F x - G x) (A-B) := by
  constructor
  · exact fun i j => (h.int i j).sub (g.int i j)
  rw [← h.mean,← g.mean]
  ext i j
  simp only [meanMat_apply,Matrix.sub_apply,integral_sub (h.int i j) (g.int i j)]

omit [Fintype X] in
theorem expect_adj (h : Expect F A) : Expect (fun x => (F x)ᴴ) Aᴴ := by
  constructor
  · exact fun i j => (h.int j i).norm.mono' (h.int j i).aestronglyMeasurable.star
      (Filter.Eventually.of_forall fun x => by simp)
  rw [meanMat_adjoint,h.mean]

theorem expect_lmul (h : Expect F A) (B : CMatrix X) : Expect (fun x => B * F x) (B*A) :=
  ⟨h.int.left B,by rw [meanMat_left h.int,h.mean]⟩

theorem expect_rmul (h : Expect F A) (B : CMatrix X) : Expect (fun x => F x * B) (A*B) :=
  ⟨h.int.right B,by rw [meanMat_right h.int,h.mean]⟩

variable [DecidableEq X]

theorem expect_pos (h : Expect F A) (hp : ∀ x, 0 ≤ F x) : 0 ≤ A :=
  h.mean ▸ meanMat_nonneg h.int hp

theorem variance (hp : ∀ x, (F x).PosSemidef) (hf : Expect F 1) (hg : Expect G B)
    (hk : Expect D K) (U : (T × T → ℂ) → CMatrix X)
    (hu : ∀ x, F x * U x = G x) (hd : ∀ x, (U x)ᴴ * F x * U x ≤ D x) :
    Bᴴ * B ≤ K := by
  have h := (expect_sub (expect_sub hk (expect_rmul (expect_adj hg) B))
    (expect_lmul hg Bᴴ)).add (hf.sandwich B)
  rw [Matrix.mul_one,sub_add_cancel] at h
  rw [← sub_nonneg]
  refine expect_pos h ?_
  intro x
  have hi := ((hp x).conjTranspose_mul_mul_same (U x-B)).nonneg
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub] at hi
  rw [← hu,conjTranspose_mul,(hp x).isHermitian.eq,← Matrix.mul_assoc Bᴴ]
  refine hi.trans ?_
  calc
    _ = (U x)ᴴ * F x * U x - (U x)ᴴ * F x * B - Bᴴ * F x * U x + Bᴴ * F x * B := by abel
    _ ≤ _ := add_le_add (sub_le_sub (sub_le_sub (hd x) le_rfl) le_rfl) le_rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
