import QuantumSwitch.Channels.Wires

/-!
# Appending and tracing a common auxiliary vector

The trace identity applies to each Kraus amplitude separately and therefore
also to any mixed input. It is the normalization step in the ABA proof.
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

universe u v w x y

variable {A : Type u} {B : Type v} {D : Type w} {E : Type x} {J : Type y}

/-- Entries for an operator whose spectator output is a common factor. -/
def withFactor (K : E → Matrix B A ℂ) (v : D → ℂ) :
    Matrix (B × (E × D)) A ℂ :=
  Matrix.of fun r a => K r.2.1 r.1 a * v r.2.2

@[simp] theorem withFactor_apply (K : E → Matrix B A ℂ) (v : D → ℂ)
    (b : B) (i : E) (d : D) (a : A) :
    withFactor K v (b,i,d) a = K i b a * v d := rfl

theorem withFactor_slice (K : E → Matrix B A ℂ) (v : D → ℂ) (i : E) (d : D) :
    slice (withFactor K v) (i,d) = v d • K i := by
  ext b a
  simp [mul_comm]

variable [Fintype D] [DecidableEq D]

theorem amp_normalized (φ : PureVector D) : ∑ d, φ.amp d * star (φ.amp d) = 1 := by
  exact φ.trace_rankOne_eq_one

/-- Attach a fixed pure state as the final register. -/
def appendPure (A : Type u) [Fintype A] [DecidableEq A] (φ : PureVector D) :
    ReferenceIsometry A (A × D) where
  matrix := Matrix.of fun r i => if r.1 = i then φ.amp r.2 else 0
  isometry := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simpa [Matrix.conjTranspose_apply, mul_comm] using amp_normalized φ
      · simp [Matrix.conjTranspose_apply, h]
    · intro a _ ha
      simp [Matrix.conjTranspose_apply, ha]
    · simp

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype E] [DecidableEq E] [Fintype J]

@[simp] theorem appendPure_apply (φ : PureVector D) (a b : A) (d : D) :
    (appendPure A φ).matrix (a,d) b = if a = b then φ.amp d else 0 := rfl

/-- Isometries preserve the normalization of an arbitrary auxiliary input. -/
def pushPure (V : ReferenceIsometry A B) (φ : PureVector A) : PureVector B where
  amp := V.matrix.mulVec φ.amp
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
      V.trace_apply_block, φ.trace_rankOne_eq_one]

omit [DecidableEq E] in
/-- Discarding the entire environment, including a normalized common factor,
leaves exactly the Kraus sum over the retained system. -/
theorem trace_withFactor (K : E → Matrix B A ℂ) (φ : PureVector D) (X : CMatrix A) :
    partialTraceB (withFactor K φ.amp * X * (withFactor K φ.amp)ᴴ) =
      MatrixMap.ofKraus K X := by
  rw [trace_slices]
  change (∑ p : E × D, slice (withFactor K φ.amp) p * X *
    (slice (withFactor K φ.amp) p)ᴴ) = ∑ i : E, K i * X * (K i)ᴴ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hφ : ∑ d, star (φ.amp d) * φ.amp d = 1 := by
    simpa only [mul_comm] using amp_normalized φ
  simp only [withFactor_slice, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Finset.sum_smul, hφ, one_smul]

/-- Tracing a whole output channel also sums over a second, hidden Kraus label.
The two labels are restored in input order. -/
theorem trace_withFactor_family (K : E → J → Matrix B A ℂ)
    (φ : PureVector D) (X : CMatrix A) :
    partialTraceB
      (MatrixMap.ofKraus (fun j => withFactor (fun i => K i j) φ.amp) X) =
      MatrixMap.ofKraus (fun ij : E × J => K ij.1 ij.2) X := by
  let M := fun j : J => withFactor (fun i => K i j) φ.amp
  change (MatrixMap.partialTraceB B (E × D)) (∑ j, M j * X * (M j)ᴴ) =
    ∑ ij : E × J, K ij.1 ij.2 * X * (K ij.1 ij.2)ᴴ
  rw [map_sum, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact trace_withFactor (fun i => K i j) φ X

end

end QuantumSwitch.Wires
