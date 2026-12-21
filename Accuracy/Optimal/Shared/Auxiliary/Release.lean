import Accuracy.Optimal.Shared.Auxiliary.Domination

/-!
# Release moment and row bound with symbolic probabilities

The program may stop at any time. A single quadrature for all possible
terminal lengths permits summation over the variable histories.
-/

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

theorem normalized (p : P.Program d q 0 0 1 X)
    (hr : 0 < R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) :
    p.pull ph pa (fun _ => 1) = 1 := by
  rw [p.total (IsStarProjection.one _) hr hh ha ht,retained_empty,factor,
    Matrix.one_kronecker_one,Matrix.one_kronecker_one]

theorem moment (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    {w : T → ℂ} (hw : lengthSq w ≤ 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) :
    p.pull ph pa (fun j => wordPower j (boost w θ)) ≤
      Real.exp (6 * η * R) • (1 : CMatrix (Wires T X 0 0)) := by
  refine (p.tilted (IsStarProjection.one _) hr hh ha ht hw hη hb hθ hc).trans ?_
  rw [factor,wordPower_empty,Matrix.one_kronecker_one]
  refine (Moments.kron_mono Matrix.PosSemidef.one
    (liveValue_empty R (IsStarProjection.one _) hw hη)).trans_eq ?_
  rw [Matrix.kronecker_smul,Matrix.one_kronecker_one]

def bad (T : Type) [Fintype T] [DecidableEq T] (h : ℕ) : Test T :=
  fun j => 1 - rowCut T j (h-1)

theorem row (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) {h : ℕ} (hp : 0 < h) :
    p.pull ph pa (bad T h) ≤
      (symDimension (Fintype.card T) h * Real.exp (-θ*h) * Real.exp (6 * η * R)) •
        (1 : CMatrix (Wires T X 0 0)) := by
  obtain ⟨F⟩ := rowRule_exists T q
  let A := symDimension (Fintype.card T) h * Real.exp (-θ*h)
  have hA : 0 ≤ A := mul_nonneg (symDimension_pos Fintype.card_pos _).le (Real.exp_pos _).le
  let c (i : Fin F.size) := A * F.weight i
  let g (i : Fin F.size) : Test T := fun j => wordPower j (boost (F.sample i) θ)
  have hm (j : ℕ) (hj : j ≤ q) : bad T h j ≤ ∑ i, c i • g i j := by
    simpa only [bad,c,g,A,Finset.smul_sum,smul_smul] using F.row_bound hj hp hθ
  refine (p.dominates ph pa (IsStarProjection.one _) (by omega) hm).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left
    (p.moment hr hh ha ht (F.unit i).le hη hb hθ hc)
    (mul_nonneg hA (F.weight_nonneg i))) (le_of_eq ?_)
  rw [← Finset.sum_smul,← Finset.mul_sum,F.weight_sum,mul_one,smul_smul]

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
