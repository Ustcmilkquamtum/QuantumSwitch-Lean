import Accuracy.Optimal.Shared.Auxiliary.Occupation

/-! # Probabilities of the measured list on every input vector -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} {P : Retirer T R}
  {ph pa : ℝ}

namespace Program

def mass (ph pa : ℝ) (p : P.Program d q m n Q X)
    (f : Test T) (ξ : Wires T X m n → ℂ) : ℝ :=
  realForm (p.pull ph pa f) ξ

theorem mass_total (p : P.Program d q 0 0 1 X)
    (hr : 0 < R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    (ξ : Wires T X 0 0 → ℂ) :
    p.mass ph pa (fun _ => 1) ξ = lengthSq ξ := by
  rw [mass,p.normalized hr hh ha ht,realForm_one]

theorem mass_nonneg (p : P.Program d q m n Q X) (hq : IsStarProjection Q)
    (ph pa : ℝ) {f : Test T} (hf : ∀ j, 0 ≤ f j) (ξ : Wires T X m n → ℂ) :
    0 ≤ p.mass ph pa f ξ := by
  suffices (p.pull ph pa f).PosSemidef from
    (Complex.le_def.mp (this.dotProduct_mulVec_nonneg ξ)).1
  clear ξ
  induction p with
  | stop =>
    rw [pull]
    exact (Matrix.PosSemidef.one.kronecker (hf _).posSemidef).kronecker
      (retained_proj _ _ hq).nonneg.posSemidef
  | skip p ih => rw [pull]; exact ih hq
  | branch Y A h p ih =>
    rw [pull]
    exact Matrix.posSemidef_sum _ fun i _ => (ih i hq).conjTranspose_mul_mul_same _
  | @send q m n Q X p ih =>
    rw [pull]
    exact Matrix.posSemidef_sum _ fun r _ =>
      (ih r (post_proj (P.rule n) d hq r)).conjTranspose_mul_mul_same _

theorem mass_le (p : P.Program d q m n Q X) (ph pa : ℝ) {f : Test T} {a : ℝ}
    (h : p.pull ph pa f ≤ a • (1 : CMatrix (Wires T X m n)))
    (ξ : Wires T X m n → ℂ) :
    p.mass ph pa f ξ ≤ a * lengthSq ξ := by
  have he : 0 ≤ realForm (a • (1 : CMatrix (Wires T X m n)) - p.pull ph pa f) ξ :=
    (Complex.le_def.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg ξ)).1
  rwa [realForm_sub,realForm_smul,realForm_one,sub_nonneg] at he

theorem released (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    {w : T → ℂ} (hw : lengthSq w = 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) (ξ : Wires T X 0 0 → ℂ) :
    p.mass ph pa (fun j => NormedSpace.exp (θ • collectiveOp j (ray w))) ξ ≤
      Real.exp (6*η*R) * lengthSq ξ := by
  simp only [occupation_exp _ hw]
  exact p.mass_le ph pa (p.moment hr hh ha ht hw.le hη hb hθ hc) ξ

theorem exceptional (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 < ph) (ha : 0 < pa) (ht : ph+pa ≤ 1)
    {h : ℕ} (hle : multiplier ph pa * R ≤ h) (ξ : Wires T X 0 0 → ℂ) :
    p.mass ph pa (bad T h) ξ ≤ Real.exp (-(R : ℝ)) * lengthSq ξ :=
  p.mass_le ph pa (p.tail hr hh ha ht hle) ξ

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
