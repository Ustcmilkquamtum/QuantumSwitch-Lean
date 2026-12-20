import QuantumSwitch.Haar.Dual.Parseval
import QuantumSwitch.Haar.Monomials

/-!
# Holomorphic coefficient matrices and the input alphabet

The right support consists only of words in the selected columns. This
condition is preserved by simultaneous permutation averaging.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K A : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  [Fintype A] {n : ℕ} (ι : K ↪ T)

def Columns (M : Matrix A (Words n T) ℂ) : Prop :=
  ∀ x y, (¬ ∃ z : Words n K, ι ∘ z = y) → M x y = 0

omit [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq T] [Fintype T] in
theorem column_unique {y z : Words n K} : ι ∘ y = ι ∘ z ↔ y = z :=
  ⟨fun h => funext fun i => ι.injective (congrFun h i), fun h => h ▸ rfl⟩

omit [DecidableEq K] [Fintype K] [DecidableEq T] [Fintype T] in
theorem Columns.left {B : Type} {M : Matrix A (Words n T) ℂ} (h : Columns ι M)
    (X : Matrix B A ℂ) : Columns ι (X * M) := by
  intro x y hy
  simp [Matrix.mul_apply, fun i => h i y hy]

omit [DecidableEq K] [Fintype A] in
theorem Columns.expand {M : Matrix A (Words n T) ℂ} (h : Columns ι M) :
    M = (M * includeWord ι n) * (includeWord ι n)ᴴ := by
  ext x y
  by_cases hy : ∃ z : Words n K, ι ∘ z = y
  · obtain ⟨z,rfl⟩ := hy
    classical
    simp [Matrix.mul_apply, include_entry, column_unique ι, apply_ite]
  · have hn (z : Words n K) : y ≠ ι ∘ z := fun he => hy ⟨z,he.symm⟩
    simp [h _ _ hy, Matrix.mul_apply, include_entry, hn]

theorem Columns.height {M : CMatrix (Words n T)} (h : Columns ι M)
    {μ : YoungDiagram} (hμ : μ.card = n) (hd : Fintype.card K < μ.colLen 0) :
    M * schur T n μ = 0 := by
  have hz : schur K n μ = 0 := by
    by_cases hk : Nonempty K
    · exact height_zero hμ hd
    · let hK := not_nonempty_iff.mp hk
      have hn : 0 < n := by have := colLen_le μ 0; omega
      let hF : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      ext x
      exact isEmptyElim (x ⟨0,hn⟩)
  have hs := congrArg Matrix.conjTranspose (include_schur (n := n) ι μ)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, schur_adjoint, schur_adjoint,
    hz, Matrix.zero_mul] at hs
  rw [h.expand ι, Matrix.mul_assoc, hs, Matrix.mul_zero]

omit [Fintype K] [DecidableEq K] in
theorem Columns.permute {M : CMatrix (Words n T)} (h : Columns ι M) (g : Perm (Fin n)) :
    Columns ι (M * (wires T n g)ᴴ) := by
  intro x y hy
  have he : M x (y ∘ g) = 0 := by
    apply h
    rintro ⟨z,hz⟩
    exact hy ⟨z ∘ g.symm, funext fun i => by simpa using congrFun hz (g.symm i)⟩
  rw [wires_unitary, Matrix.mul_apply]
  simp [wires_apply, mul_ite]
  exact he

def average (M : CMatrix (Words n T)) : CMatrix (Words n T) :=
  (n.factorial : ℂ)⁻¹ • ∑ g, wires T n g * M * (wires T n g)ᴴ

theorem average_symmetric (M : CMatrix (Words n T)) : Symmetric (average M) := by
  intro g
  unfold Commute SemiconjBy
  rw [average, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => wires T n h * M * (wires T n h)ᴴ * wires T n g)]
  refine sum_congr rfl fun h _ => ?_
  rw [show Equiv.mulLeft g h = g * h from rfl, map_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc _ ((wires T n h)ᴴ * _), Matrix.mul_assoc (wires T n h)ᴴ,
    wires_unitary T n g, ← map_mul (wires T n) g⁻¹ g, inv_mul_cancel, map_one]
  simp only [Matrix.mul_one, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
theorem Columns.average {M : CMatrix (Words n T)} (h : Columns ι M) :
    Columns ι (Dual.average M) := by
  intro x y hy
  rw [Dual.average, Matrix.smul_apply, Matrix.sum_apply]
  have hz (g : Perm (Fin n)) : (wires T n g * M * (wires T n g)ᴴ) x y = 0 :=
    ((h.left ι _).permute ι g) _ _ hy
  simp only [hz, sum_const_zero, smul_zero]

theorem coeff_average (M : CMatrix (Words n T)) :
    coeff (rep n) (average M) = coeff (rep n) M := by
  funext U
  have he (g : Perm (Fin n)) :
      ((wires T n g * M * (wires T n g)ᴴ)ᴴ * rep n U).trace =
      (Mᴴ * rep n U).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      ← (rep_perm U g).eq, ← Matrix.mul_assoc (wires T n g)ᴴ, wires_unitary,
      ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  simp only [coeff, average, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, he, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, star_inv₀, star_natCast]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by positivity : (n.factorial : ℂ) ≠ 0)]

end QuantumSwitch.Haar.Dual
