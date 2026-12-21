import Accuracy.Optimal.Sectors.Resolve

/-! # Fixed contractions of the unrecorded memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

def carry (D : Matrix Y X ℂ) (v : Tape k n × X → ℂ) : Tape k n × Y → ℂ :=
  ((1 : CMatrix (Tape k n)) ⊗ₖ D) *ᵥ v

variable {D : Matrix Y X ℂ} {v : Tape k n × X → ℂ} {w : Tape k n × Y → ℂ}

theorem carry_at (D : Matrix Y X ℂ) (v : Tape k n × X → ℂ) (p : Tape k n) (y : Y) :
    carry D v (p,y) = (D *ᵥ fun x => v (p,x)) y := by
  simp [carry,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem carry_record (D : Matrix Y X ℂ) (v : Tape k n × X → ℂ) (B : CMatrix (Tape k n)) :
    (B ⊗ₖ (1 : CMatrix Y)) *ᵥ carry D v =
      carry D ((B ⊗ₖ (1 : CMatrix X)) *ᵥ v) := by
  simp only [carry,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem carry_weight (h : Bound 1 D) (v : Tape k n × X → ℂ) : weight (carry D v) ≤ weight v :=
  (h.tensor_left v).trans_eq (one_mul _)

theorem carry_energy (h : Bound 1 D) (v : Tape k n × X → ℂ) (u : Axes k) (t : ℝ) :
    energy (u.shade n t ⊗ₖ (1 : CMatrix Y)) (carry D v) ≤
      energy (u.shade n t ⊗ₖ (1 : CMatrix X)) v := by
  have he (Z : Register) :
      (u.shade n (t/2) ⊗ₖ (1 : CMatrix Z))ᴴ * (u.shade n (t/2) ⊗ₖ (1 : CMatrix Z)) =
        u.shade n t ⊗ₖ (1 : CMatrix Z) := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,u.shade_adj,u.shade_add,
      add_halves,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← he X,← he Y,energy_gram,energy_gram,carry_record]
  exact carry_weight h _

theorem carry_strip (hi : Dᴴ * D = 1) (hw : w = carry D v) : carry Dᴴ w = v := by
  rw [hw,carry,carry,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,hi,
    Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_mulVec]

theorem iso_contract (hi : Dᴴ * D = 1) : Bound 1 D := by
  intro x
  rw [← energy_one,energy_pull,Matrix.mul_one,hi,energy_one,one_mul]

theorem recover_energy (hi : Dᴴ * D = 1) (hw : w = carry D v) (u : Axes k) (t : ℝ) :
    energy (u.shade n t ⊗ₖ (1 : CMatrix X)) v ≤
      energy (u.shade n t ⊗ₖ (1 : CMatrix Y)) w := by
  rw [← carry_strip hi hw]
  exact carry_energy ((iso_contract hi).adjoint zero_le_one) w u t

theorem recover_weight (hi : Dᴴ * D = 1) (hw : w = carry D v) (B : CMatrix (Tape k n)) :
    weight ((B ⊗ₖ (1 : CMatrix X)) *ᵥ v) ≤ weight ((B ⊗ₖ (1 : CMatrix Y)) *ᵥ w) := by
  rw [← carry_strip hi hw,carry_record]
  exact carry_weight ((iso_contract hi).adjoint zero_le_one) _

def Supports (f : FrameFn k n X) (A T : ℝ) : Prop :=
  ∃ F : Field k n X, actual F = f ∧ Calibrated F A T

theorem Supports.sectors [NeZero k] {f : FrameFn k n X} (h : Supports f A T) :
    SectorBound (small A) (large A) (threshold A) T f := by
  obtain ⟨F,rfl,hF⟩ := h
  exact hF.sectors

theorem Supports.post {f : FrameFn k n X} (h : Supports f A T) (hd : Bound 1 D) :
    Supports (memory D f) A T := by
  obtain ⟨F,rfl,hF⟩ := h
  refine ⟨fun g => carry D (F g),rfl,⟨hF.large,hF.full,?_,fun V =>
    (carry_weight hd _).trans (hF.weight V),?_,?_,?_,?_⟩⟩
  · intro y
    exact Algebraic.sum _ fun x => (Algebraic.const _).mul (hF.polynomial x)
  · intro u V t ht hb
    exact (carry_energy hd _ _ _).trans (hF.count u V ht hb)
  · intro u V g hg
    rw [Axes.act,carry_record]
    exact (carry_weight hd _).trans (hF.record u V hg)
  · intro V g hg
    exact (carry_weight hd _).trans (hF.tests V hg)
  intro V w hw
  exact (carry_weight hd _).trans (hF.line V hw)

end QuantumSwitch.Accuracy.Optimal.Sectors
