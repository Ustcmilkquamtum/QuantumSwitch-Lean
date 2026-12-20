import QIT.Channels.Stinespring

/-!
# Wiring identities for finite-dimensional channels

Each identity acts on all matrices. In particular the spectator register can be
entangled with the input, and no product-state reduction is assumed.
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

universe u v w x y

variable {A : Type u} {B : Type v} {C : Type w} {R : Type x} {I : Type y}

section MatrixIdentities

/-- Expose a single environment coefficient of an operator. -/
def slice (V : Matrix (B × R) A ℂ) (r : R) : Matrix B A ℂ :=
  V.submatrix (fun b => (b,r)) id

@[simp] theorem slice_apply (V : Matrix (B × R) A ℂ) (r : R) (b : B) (a : A) :
    slice V r b a = V (b,r) a := rfl

/-- Tensor a rectangular operator with a spectator identity. -/
def keep (R : Type x) [DecidableEq R] (V : Matrix B A ℂ) :
    Matrix (B × R) (A × R) ℂ :=
  Matrix.kronecker V (1 : CMatrix R)

@[simp] theorem keep_apply [DecidableEq R] (V : Matrix B A ℂ) (b : B) (r : R)
    (a : A) (s : R) : keep R V (b,r) (a,s) = if r = s then V b a else 0 := by
  simp [keep, Matrix.kronecker, Matrix.one_apply, mul_ite]

variable [Fintype A] [Fintype R] [DecidableEq R]

theorem keep_mul_apply (V : Matrix B A ℂ) (X : Matrix (A × R) C ℂ)
    (b : B) (r : R) (p : C) :
    (keep R V * X) (b,r) p = ∑ a, V b a * X (a,r) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [ite_mul]

theorem keep_mulVec_apply (V : Matrix B A ℂ) (ψ : A × R → ℂ) (b : B) (r : R) :
    (keep R V).mulVec ψ (b,r) = ∑ a, V b a * ψ (a,r) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem mul_keep_adjoint_apply (V : Matrix B A ℂ) (X : Matrix C (A × R) ℂ)
    (p : C) (b : B) (r : R) :
    (X * (keep R V)ᴴ) p (b,r) = ∑ a, X p (a,r) * Vᴴ a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.conjTranspose_apply, apply_ite]

theorem keep_sandwich_apply (V : Matrix B A ℂ) (X : CMatrix (A × R))
    (b b' : B) (r s : R) :
    (keep R V * X * (keep R V)ᴴ) (b,r) (b',s) =
      (V * X.submatrix (fun i => (i,r)) (fun j => (j,s)) * Vᴴ) b b' := by
  rw [mul_keep_adjoint_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [keep_mul_apply, Matrix.mul_apply]
  rfl

end MatrixIdentities

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
variable [Fintype I]

omit [Fintype C] [DecidableEq C] in
/-- Relabeling output wires is multiplication on the left by the corresponding
permutation matrix. -/
theorem rewire_mul_apply (e : A ≃ B) (X : Matrix A C ℂ) (b : B) (p : C) :
    ((ReferenceIsometry.ofEquiv e).matrix * X) b p = X (e.symm b) p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b)]
  · simp [ReferenceIsometry.ofEquiv_matrix_apply]
  · intro a _ ha
    have h : b ≠ e a := fun hb => ha (by rw [hb, e.symm_apply_apply])
    simp [ReferenceIsometry.ofEquiv_matrix_apply, h]
  · simp

omit [DecidableEq R] in
/-- Tracing out an environment carried by a single operator gives its slices
as a Kraus family. No TP assumption on this single operator is needed. -/
theorem trace_slices (V : Matrix (B × R) A ℂ) (X : CMatrix A) :
    partialTraceB (V * X * Vᴴ) = MatrixMap.ofKraus (slice V) X := by
  ext b b'
  simp only [partialTraceB, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, slice_apply]

theorem outputChannel_slices (V : ReferenceIsometry A (B × R)) :
    V.outputChannel.map = MatrixMap.ofKraus (slice V.matrix) := by
  apply LinearMap.ext
  intro X
  rw [ReferenceIsometry.outputChannel_map, trace_slices]

/-- Extend a Kraus representation through an arbitrary spectator system. -/
theorem prod_id_ofKraus (R : Type x) [Fintype R] [DecidableEq R]
    (Φ : Channel A B) {K : I → Matrix B A ℂ} (h : Φ.map = MatrixMap.ofKraus K) :
    (Φ.prod (Channel.idChannel R)).map = MatrixMap.ofKraus (fun i => keep R (K i)) := by
  apply LinearMap.ext
  intro X
  ext ⟨b,r⟩ ⟨b',s⟩
  change MatrixMap.kron Φ.map (Channel.idChannel R).map X (b,r) (b',s) = _
  rw [MatrixMap.kron_idChannel_apply_slice, h]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (keep_sandwich_apply (K i) X b b' r s).symm

/-- One operator represents an isometric channel on the entire input memory. -/
theorem prod_id_isometry (R : Type x) [Fintype R] [DecidableEq R]
    (V : ReferenceIsometry A B) (X : CMatrix (A × R)) :
    ((Channel.ofReferenceIsometry V).prod (Channel.idChannel R)).map X =
      keep R V.matrix * X * (keep R V.matrix)ᴴ := by
  rw [prod_id_ofKraus R (Channel.ofReferenceIsometry V)
    (K := fun _ : Unit => V.matrix) rfl]
  simp [MatrixMap.ofKraus]

theorem post_isometry {Φ : Channel A B} {Ψ : Channel B C}
    {K : I → Matrix B A ℂ} {V : Matrix C B ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (hΨ : ∀ X, Ψ.map X = V * X * Vᴴ) :
    (Ψ.comp Φ).map = MatrixMap.ofKraus (fun i => V * K i) := by
  apply LinearMap.ext
  intro X
  change Ψ.map (Φ.map X) = _
  rw [hΨ, hΦ]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pre_isometry {Φ : Channel A B} {Ψ : Channel B C}
    {K : I → Matrix C B ℂ} {V : Matrix B A ℂ}
    (hΦ : ∀ X, Φ.map X = V * X * Vᴴ) (hΨ : Ψ.map = MatrixMap.ofKraus K) :
    (Ψ.comp Φ).map = MatrixMap.ofKraus (fun i => K i * V) := by
  apply LinearMap.ext
  intro X
  change Ψ.map (Φ.map X) = _
  rw [hΦ, hΨ]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem comp_isometry {Φ : Channel A B} {Ψ : Channel B C}
    {V : Matrix B A ℂ} {W : Matrix C B ℂ}
    (hΦ : ∀ X, Φ.map X = V * X * Vᴴ) (hΨ : ∀ X, Ψ.map X = W * X * Wᴴ)
    (X : CMatrix A) :
    (Ψ.comp Φ).map X = (W * V) * X * (W * V)ᴴ := by
  change Ψ.map (Φ.map X) = _
  rw [hΨ, hΦ, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem channel_eq_of_map_eq {Φ Ψ : Channel A B} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

end

end QuantumSwitch.Wires
