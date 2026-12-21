import Accuracy.Optimal.Precision.RowNorm

/-! # Transporting a derivative row to a chronological insertion -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace RowNorm

variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
    {a : ℝ} {A : I → Matrix Y X ℂ}

theorem pre_iso [DecidableEq Z] {M : Matrix X Z ℂ}
    (h : RowNorm a A) (ha : 0 ≤ a) (hm : Mᴴ * M = 1) :
    RowNorm a (fun i => A i * M) := by
  simpa only [mul_one] using! h.pre ha (iso_bound hm)

theorem insert [DecidableEq X] [DecidableEq Y] {s : ℕ}
    {F : Filtration Z} {W : Matrix Y X ℂ} (L : F.Site s W)
    (h : RowNorm a A) (ha : 0 ≤ a) :
    RowNorm a (fun i => L.insert (A i)) :=
  h.place ha L.isoAfter L.isoBefore

omit [Fintype Z] in
theorem gramKR {M : Matrix X Z ℂ} (N P : Matrix Y X ℂ) :
    (N * M)ᴴ * (P*M) = Mᴴ * (Nᴴ * P) * M := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end RowNorm

open Moments Transcript World

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)
  [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (p : Trial K)


variable {I : Type} [Fintype I] (s : Fin q)
    {a : ℝ} {M : I → Box k K}

omit [NeZero k] [NeZero K] in
theorem row_first (h : RowNorm a (fun i => Iso.expose (M i))) (ha : 0 ≤ a) :
    RowNorm a (fun i => L.first (M i) s) := by
  let H := L.deck.gate s
  have hm := (h.right (Z := H.R)).pre_iso ha H.isoU
  apply ((hm.right (Z := L.tapes.live s.castSucc)).left
    (Z := Transcript k s.val s.val)).of_gram
  intro i j
  rw [gramA]
  simp only [H, Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,RowNorm.gramKR, Iso.expose_gram]
  rfl

omit [NeZero k] [NeZero K] in
theorem row_second (h : RowNorm a (fun i => Iso.expose (M i))) (ha : 0 ≤ a) :
    RowNorm a (fun i => L.second (M i) s) := by
  let H := L.deck.gate s
  have hm := (h.right (Z := H.S)).pre_iso ha H.isoV
  apply ((hm.right (Z := L.tapes.mid s)).left
    (Z := Transcript k (s.val+1) s.val)).of_gram
  intro i j
  rw [gramB]
  simp only [H,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,RowNorm.gramKR, Iso.expose_gram]
  rfl

theorem row_insertA (h : RowNorm a (fun i => Iso.expose (M i))) (ha : 0 ≤ a) :
    RowNorm a (fun i => L.insertA G O F s (M i)) :=
  (L.row_first s h ha).insert ((L.plan G O F).siteA s) ha

theorem row_insertB (h : RowNorm a (fun i => Iso.expose (M i))) (ha : 0 ≤ a) :
    RowNorm a (fun i => L.insertB G O F s (M i)) :=
  (L.row_second s h ha).insert ((L.plan G O F).siteB s) ha

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
