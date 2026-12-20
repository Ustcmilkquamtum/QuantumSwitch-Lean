import Accuracy.Lower.Encoded.Tree

/-! # One attempt to obtain the Choi program of an active channel -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker ComplexConjugate

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} [NeZero k]

def pair (k : ℕ) [NeZero k] : State (Index k) :=
  State.maximallyEntangled (Equiv.refl (Fin k))

def attempt (P : Probability) (k : ℕ) (X : Type) : Tap P k (X × Index k) (X × Fin k) where
  split := (Equiv.prodAssoc X (Fin k) (Fin k)).symm
  flip := Equiv.refl _
  amount _ := P.p
  valid _ := ⟨P.nonneg,le_rfl⟩

omit [NeZero k] [Fintype X] in
theorem attempt_step (P : Probability) (u : Bool) (M : CMatrix (Fin k)) :
    (attempt P k X).step u M =
      (amplitude P.p u : ℂ) • ((1 : CMatrix X) ⊗ₖ ((1 : CMatrix (Fin k)) ⊗ₖ M)) := by
  ext ⟨x,i,j⟩ ⟨y,s,t⟩
  cases u <;> by_cases hx : x = y <;> by_cases hi : i = s <;>
    simp [attempt,Tap.step,Tap.origin,Tap.route,Matrix.kroneckerMap_apply,hx,hi]

omit [NeZero k] in
theorem scale_product {U : Type} [Fintype U] (a : ℝ) (M ρ : CMatrix U) :
    ((a:ℂ) • M) * ρ * ((a:ℂ) • M)ᴴ = ((a^2:ℝ):ℂ) • (M * ρ * Mᴴ) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← starRingEnd_apply,Complex.conj_ofReal,Complex.ofReal_pow,sq]

omit [NeZero k] in
theorem attempt_fail (P : Probability) (A : Active k) (ρ : CMatrix (X × Index k)) :
    (attempt P k X).branch A false ρ = ((1-P.p:ℝ):ℂ) • ρ := by
  simp only [Tap.branch,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_unique,
    attempt_step,Matrix.one_kronecker_one,scale_product]
  change ((P.a^2:ℝ):ℂ) • ((1 : CMatrix _) * ρ * (1 : CMatrix _)ᴴ) = _
  rw [P.a_sq,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

omit [NeZero k] in
theorem left_id_sum (A : Active k) (ρ : CMatrix (Index k)) :
    ∑ i, ((1 : CMatrix (Fin k)) ⊗ₖ A.kraus i) * ρ *
      ((1 : CMatrix (Fin k)) ⊗ₖ A.kraus i)ᴴ =
      ((Channel.idChannel (Fin k)).prod A).map ρ := by
  ext ⟨u,x⟩ ⟨v,y⟩
  change _ = MatrixMap.kron (Channel.idChannel (Fin k)).map A.map ρ (u,x) (v,y)
  rw [MatrixMap.kron_idChannel_left_apply_slice,A.map_eq_ofKraus]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun t _ => ?_
    change _ = (A.kraus i * Matrix.of (fun j j' => ρ (u,j) (v,j'))) x t * (A.kraus i)ᴴ t y
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single u]
    · simp [Matrix.kroneckerMap_apply]
    · intro a _ ha
      simp [Matrix.kroneckerMap_apply,ha.symm]
    · simp
  · intro a _ ha
    simp [Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,ha.symm]
  · simp

theorem attempt_success (P : Probability) (A : Active k) (ρ : CMatrix X) :
    (attempt P k X).branch A true (ρ ⊗ₖ (pair k).matrix) =
      (P.p:ℂ) • (ρ ⊗ₖ (Port.choiState A).matrix) := by
  have h : amplitude P.p true ^ 2 = P.p := P.root_sq
  simp only [Tap.branch,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    attempt_step,scale_product,h,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,
    ← Finset.smul_sum]
  have he : (Port.choiState A).matrix = ((Channel.idChannel (Fin k)).prod A).map
      (pair k).matrix := rfl
  rw [he,← left_id_sum]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  congr 1
  ext x y
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
