import Accuracy.Optimal.Sectors.Commute

/-! # Full Schur projections in the common Haar realization -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open scoped Classical

def diagrams (L : Layers) : Finset YoungDiagram :=
  Finset.univ.biUnion fun i => Young.shapes (L.degree i)

theorem has_shape (L : Layers) (i : L.labels) :
    Young.shapes (L.degree i) ⊆ diagrams L := fun _ h =>
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩

variable (L : Layers) (k n : ℕ) (X : Register)

def part (μ : YoungDiagram) (i : L.labels) : CMatrix (L.Piece (Data k) i) :=
  if μ.card = L.degree i then Young.schur (Data k) (L.degree i) μ else 0

def shape (μ : YoungDiagram) : CMatrix (X × Cloud L k n) :=
  onFrame X n (L.diag (part L k μ))

theorem shape_adjoint (μ : YoungDiagram) : (shape L k n X μ)ᴴ = shape L k n X μ := by
  simp only [shape,onFrame,lift_adj,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Layers.diag_adjoint]
  have he : ∀ i, (part L k μ i)ᴴ = part L k μ i := by
    intro i
    unfold part
    split <;> simp [Young.schur_adjoint]
  simp only [he]

theorem shape_square (μ : YoungDiagram) :
    shape L k n X μ * shape L k n X μ = shape L k n X μ := by
  simp only [shape,onFrame,← lift_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Layers.diag_mul]
  have he : ∀ i, part L k μ i * part L k μ i = part L k μ i := by
    intro i
    unfold part
    split <;> simp [Young.schur_square]
  simp only [he]

theorem shape_orthogonal {μ ν : YoungDiagram} (hne : μ ≠ ν) :
    shape L k n X μ * shape L k n X ν = 0 := by
  have he : ∀ i, part L k μ i * part L k ν i = 0 := by
    intro i
    unfold part
    split_ifs <;> simp [Young.schur_orthogonal _ _ hne]
  have hz : L.diag (T:=Data k) (fun _ => 0) = 0 := Matrix.blockDiagonal'_zero
  simp only [shape,onFrame,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Layers.diag_mul,he,hz,Matrix.zero_kronecker,liftOp,Matrix.kronecker_zero]

theorem shape_weight (f : YoungDiagram → ℝ) :
    ∑ μ ∈ diagrams L, f μ • shape L k n X μ = onFrame X n
      (L.diag fun i => ∑ μ ∈ Young.shapes (L.degree i),
        f μ • Young.schur (Data k) (L.degree i) μ) := by
  have hs (i : L.labels) : ∑ μ ∈ diagrams L, f μ • part L k μ i =
      ∑ μ ∈ Young.shapes (L.degree i), f μ • Young.schur (Data k) (L.degree i) μ := by
    rw [← Finset.sum_subset (has_shape L i) (f := fun μ => f μ • part L k μ i)
      (fun μ _ hμ => by simp [part,Young.mem_shapes.not.mp hμ])]
    exact Finset.sum_congr rfl fun μ hμ => by simp [part,Young.mem_shapes.mp hμ]
  ext ⟨x,⟨i,r⟩,s⟩ ⟨y,⟨j,a⟩,b⟩
  by_cases hij : i = j
  · subst j
    simp only [shape,onFrame,liftOp,Matrix.sum_apply,Matrix.kroneckerMap_apply,
      Matrix.smul_apply,Complex.real_smul,L.diag_same,← hs]
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [shape,onFrame,liftOp,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,L.diag_ne _ hij,zero_mul,mul_zero,smul_zero,Finset.sum_const_zero]

theorem shape_total : ∑ μ ∈ diagrams L, shape L k n X μ = 1 := by
  have he := shape_weight L k n X (fun _ => 1)
  simp only [one_smul,Young.schur_sum] at he
  have hi : L.diag (T:=Data k) (fun _ => 1) = 1 := Matrix.blockDiagonal'_one
  rw [he,onFrame,hi,Matrix.one_kronecker_one,lift_one]

end QuantumSwitch.Accuracy.Optimal.Sectors
