import Accuracy.Optimal.Precision.PadOrder

/-! # Uniform measurement of a recovered record coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ} [NeZero k]

namespace Blank
open Shared Shared.ColumnSite

variable {X : Register} {Y : Type} [Fintype Y] [DecidableEq Y]

def test (f : X ≃ Tape k q × Y) (b : Bit) (t : Fin q) : CMatrix (Fin k × X) :=
  let g := Prod.map (id : Fin k → Fin k) f
  (join3 (slot b t) (1 : CMatrix Y)).submatrix g g

theorem measure (f : X ≃ Tape k q × Y) (b : Bit) (T : Finset (Fin q)) :
    ∃ J : Readout k X, ∑ t ∈ T, test f b t ≤ ((k:ℝ)^2 + T.card) • J.rays := by
  let u : X → (Words q (Fin k) × Park k q) × Y :=
    fun x => (project b (f x).1,(f x).2)
  have hu : Function.Injective u := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact f.injective (Prod.ext (project_injective b h₁) h₂)
  obtain ⟨J,hJ⟩ := Readout.restrict
    (((direction_bell_subset (Fin k) T).spectator (Park k q)).spectator Y) u hu
  rw [Fintype.card_fin] at hJ
  refine ⟨J,le_trans ?_ hJ⟩
  let g := Prod.map (id : Fin k → Fin k) f
  let j := Prod.map (id : Fin k → Fin k) (project (k := k) (q := q) b)
  have hh (t : Fin q) :
      test f b t ≤ (join3 ((join3 (Score.port (1 : CMatrix (Fin k)) t)
          (1 : CMatrix (Park k q))).submatrix j j) (1 : CMatrix Y)).submatrix g g :=
    Matrix.le_iff.mpr ((Matrix.le_iff.mp (join3_mono (site_le (k := k) b t)
      (zero_le_one : (0:CMatrix Y) ≤ 1))).submatrix g)
  refine (Finset.sum_le_sum (s := T) fun t _ => hh t).trans_eq ?_
  ext ⟨i,x⟩ ⟨l,y⟩
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,join3_entry,j,u,g,Prod.map,id_eq,
    Finset.sum_mul]

end Blank

end QuantumSwitch.Accuracy.Optimal.Precision
