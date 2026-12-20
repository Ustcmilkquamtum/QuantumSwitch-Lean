import QuantumSwitch.Stinespring.Ordinary.Circuit

/-!
# The auxiliary overlap in ordinary ABA

The control blocks are computed on arbitrary matrices. Tracing out the data
wire D pairs the two A labels through a Gram matrix. In the two diagonal
blocks the unused A channel instead contributes a scalar of one.
-/

namespace QuantumSwitch.OrdinaryABA

open QIT Matrix QuantumSwitch.Wires

noncomputable section

universe u v w

variable {T : Type u} [Fintype T] [DecidableEq T]
variable (φ : PureVector T) (a b a' : CMatrix T)

/-- The two data paths can have different A labels. -/
def path (c : Fin 2) : CMatrix T := if c = 0 then b * a else a' * b

def extra (c : Fin 2) : T → ℂ :=
  if c = 0 then a'.mulVec φ.amp else a.mulVec φ.amp

/-- First argument on the bra and second on the ket. -/
def overlap (a₀ a₁ : CMatrix T) : ℂ :=
  ∑ d, a₁.mulVec φ.amp d * star (a₀.mulVec φ.amp d)

theorem overlap_eq (a₀ a₁ : CMatrix T) :
    overlap φ a₀ a₁ = star φ.amp ⬝ᵥ ((a₀ᴴ * a₁).mulVec φ.amp) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem slice_block (X : CMatrix (Fin 2 × T)) (c c' : Fin 2) (d : T) :
    controlBlock
      (slice (kraus φ a b a') d * X * (slice (kraus φ a b a') d)ᴴ) c c' =
      (extra φ a a' c d * star (extra φ a a' c' d)) •
        (path a b a' c * controlBlock X c c' * (path a b a' c')ᴴ) := by
  have hk (i j : Fin 2) (x y : T) :
      slice (kraus φ a b a') d (i,x) (j,y) =
        if i = j then path a b a' i x y * extra φ a a' i d else 0 := by
    by_cases hi : i = 0 <;> simp [kraus_apply, path, extra, hi]
  ext x y
  simp only [controlBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, hk, Matrix.smul_apply, smul_eq_mul]
  simp [ite_mul, apply_ite, Finset.sum_ite_irrel, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem discard_block (X : CMatrix (Fin 2 × T)) (c c' : Fin 2) :
    controlBlock (partialTraceB (kraus φ a b a' * X * (kraus φ a b a')ᴴ)) c c' =
      (∑ d, extra φ a a' c d * star (extra φ a a' c' d)) •
        (path a b a' c * controlBlock X c c' * (path a b a' c')ᴴ) := by
  rw [trace_slices, Finset.sum_smul]
  simp_rw [← slice_block]
  ext x y
  simp only [controlBlock_apply, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J]
variable (A B : Channel T T) {K : I → CMatrix T} {L : J → CMatrix T}
variable (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L)
include hA

theorem sum_overlap : ∑ i, overlap φ (K i) (K i) = 1 := by
  have h := A.tracePreserving (rankOneMatrix φ.amp)
  rw [hA, φ.trace_rankOne_eq_one] at h
  change (∑ i, K i * rankOneMatrix φ.amp * (K i)ᴴ).trace = 1 at h
  rw [Matrix.trace_sum] at h
  simp_rw [← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose] at h
  exact h

include hB

theorem circuit_block (X : CMatrix (Fin 2 × T)) (c c' : Fin 2) :
    controlBlock ((circuit φ A B).map X) c c' =
      ∑ i, ∑ j, ∑ k, (∑ d, extra φ (K i) (K k) c d * star (extra φ (K i) (K k) c' d)) •
        (path (K i) (L j) (K k) c * controlBlock X c c' *
          (path (K i) (L j) (K k) c')ᴴ) := by
  change controlBlock ((MatrixMap.partialTraceB (Fin 2 × T) T) ((joint φ A B).map X)) c c' = _
  rw [joint_map φ A B hA hB]
  simp_rw [← discard_block]
  ext x y
  simp only [controlBlock_apply, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, map_sum, MatrixMap.partialTraceB_apply, Matrix.sum_apply]

/-- The crossed term has the Gram weight ⟨φ|Aᵢ† Aₖ|φ⟩. -/
theorem off_diagonal (X : CMatrix (Fin 2 × T)) :
    controlBlock ((circuit φ A B).map X) 0 1 =
      ∑ i, ∑ k, overlap φ (K i) (K k) •
        ∑ j, L j * K i * controlBlock X 0 1 * (K k * L j)ᴴ := by
  rw [circuit_block φ A B hA hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [path, extra, overlap, Finset.smul_sum]

theorem diagonal_zero (X : CMatrix (Fin 2 × T)) :
    controlBlock ((circuit φ A B).map X) 0 0 =
      B.map (A.map (controlBlock X 0 0)) := by
  rw [circuit_block φ A B hA hB, hA, hB, ← switchMap_block_zero, switchMap_block]
  have hs := sum_overlap φ A hA
  simp [overlap] at hs
  simp [path, extra, orderedOp, ← Finset.sum_smul, hs]

theorem diagonal_one (X : CMatrix (Fin 2 × T)) :
    controlBlock ((circuit φ A B).map X) 1 1 =
      A.map (B.map (controlBlock X 1 1)) := by
  rw [circuit_block φ A B hA hB, hA, hB, ← switchMap_block_one, switchMap_block,
    Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hs := sum_overlap φ A hA
  simp [overlap] at hs
  simp [path, extra, orderedOp, ← Finset.sum_smul, hs]

end

end QuantumSwitch.OrdinaryABA
