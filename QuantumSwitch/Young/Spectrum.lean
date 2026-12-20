import QuantumSwitch.Young.Transpositions
import QIT.Util.Matrix.JointDiagonalization
import Mathlib.Tactic.Module

/-!
# Adjacent moves on the joint spectrum

Write a weight for the list of eigenvalues of the successive Jucys–Murphy
operators. This file obtains the local Young rules directly from the group
relations. The unnormalized interchange vector avoids division by a gap.
-/

open Equiv Matrix
open scoped ComplexOrder Function
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  (ρ : Perm (Fin n) →* Matrix E E ℂ)

/-- This is automatic for an action by unitary matrices. -/
def UnitaryRep : Prop := ∀ g, (ρ g)ᴴ = ρ g⁻¹

variable {ρ}

theorem UnitaryRep.s (h : UnitaryRep ρ) (i j : Fin n) : (S ρ i j)ᴴ = S ρ i j :=
  h (swap i j)

theorem UnitaryRep.x (h : UnitaryRep ρ) (i : Fin n) : (X ρ i).IsHermitian := by
  unfold IsHermitian X
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => h.s i j

variable (ρ)

theorem commuting : Pairwise (Commute on X ρ) := fun i j _ => X_comm ρ i j

def Joint (x : Fin n → ℝ) (v : E → ℂ) : Prop :=
  ∀ i, X ρ i *ᵥ v = x i • v

def Weight (x : Fin n → ℝ) : Prop := ∃ v, v ≠ 0 ∧ Joint ρ x v

variable {ρ} {x : Fin n → ℝ} {v : E → ℂ} {i j k : Fin n}

def row (h : UnitaryRep ρ) (a : E) (i : Fin n) : ℝ :=
  QIT.jointMatrixEigenvalues h.x (commuting ρ) i a

def vec (h : UnitaryRep ρ) (a : E) : E → ℂ := QIT.jointMatrixBasis h.x (commuting ρ) a

theorem vec_joint (h : UnitaryRep ρ) (a : E) : Joint ρ (row h a) (vec h a) :=
  fun i => QIT.mulVec_jointMatrixBasis h.x (commuting ρ) i a

theorem vec_ne (h : UnitaryRep ρ) (a : E) : vec h a ≠ 0 := by
  intro h0
  apply (QIT.jointMatrixBasis h.x (commuting ρ)).orthonormal.ne_zero a
  exact WithLp.ofLp_injective 2 h0

theorem row_weight (h : UnitaryRep ρ) (a : E) : Weight ρ (row h a) :=
  ⟨vec h a, vec_ne h a, vec_joint h a⟩

theorem Weight.first (hx : Weight ρ x) (hi : i.val = 0) : x i = 0 := by
  obtain ⟨v,hv,e⟩ := hx
  apply smul_left_injective ℝ hv
  dsimp only
  rw [← e i, X_first ρ hi, zero_mulVec, zero_smul]

theorem Joint.high (e : Joint ρ x v) (hij : i.val + 1 = j.val) :
    X ρ j *ᵥ (S ρ i j *ᵥ v) = v + x i • (S ρ i j *ᵥ v) := by
  rw [mulVec_mulVec, adjacent ρ hij, add_mulVec, one_mulVec, ← mulVec_mulVec, e i, mulVec_smul]

theorem Joint.low (e : Joint ρ x v) (hij : i.val + 1 = j.val) :
    X ρ i *ᵥ (S ρ i j *ᵥ v) = x j • (S ρ i j *ᵥ v) - v := by
  apply eq_sub_iff_add_eq.mpr
  have a := congrArg (fun M => M *ᵥ v) (adjacent' ρ hij)
  rw [← mulVec_mulVec, e j, mulVec_smul, add_mulVec, one_mulVec, ← mulVec_mulVec] at a
  rw [add_comm, a]

omit [DecidableEq E] in
theorem hermitian_pair {A : Matrix E E ℂ} (h : Aᴴ = A) (u w : E → ℂ) :
    star u ⬝ᵥ (A *ᵥ w) = star (A *ᵥ u) ⬝ᵥ w := by
  rw [star_mulVec, h, dotProduct_mulVec]

theorem Joint.gap (e : Joint ρ x v) (h : UnitaryRep ρ) (hij : i.val + 1 = j.val) :
    (x j - x i) • (star v ⬝ᵥ (S ρ i j *ᵥ v)) = star v ⬝ᵥ v := by
  have a := hermitian_pair (h.x j).eq v (S ρ i j *ᵥ v)
  rw [e.high hij, dotProduct_add, dotProduct_smul, e j, star_smul, star_trivial (x j),
    smul_dotProduct] at a
  rw [sub_smul, ← a, add_sub_cancel_right]

theorem Weight.adj_ne (hx : Weight ρ x) (h : UnitaryRep ρ)
    (hij : i.val + 1 = j.val) : x i ≠ x j := by
  obtain ⟨v,hv,e⟩ := hx
  intro he
  have a := e.gap h hij
  rw [he, sub_self, zero_smul] at a
  exact hv (dotProduct_star_self_eq_zero.mp a.symm)

theorem Joint.interchange (e : Joint ρ x v) (hij : i.val + 1 = j.val) :
    Joint ρ (x ∘ swap i j) ((x j - x i) • (S ρ i j *ᵥ v) - v) := by
  intro k
  rw [mulVec_sub, mulVec_smul, e k, Function.comp_apply]
  by_cases hi : k = i
  · subst k
    rw [e.low hij, swap_apply_left]
    module
  by_cases hj : k = j
  · subst k
    rw [e.high hij, swap_apply_right]
    module
  rw [mulVec_mulVec, ← (adjacent_other ρ hij hi hj).eq, ← mulVec_mulVec, e k,
    mulVec_smul, swap_apply_of_ne_of_ne hi hj]
  module

theorem Weight.swap (hx : Weight ρ x) (hij : i.val + 1 = j.val)
    (hd : (x j - x i)^2 ≠ 1) : Weight ρ (x ∘ Equiv.swap i j) := by
  obtain ⟨v,hv,e⟩ := hx
  refine ⟨_, ?_, e.interchange hij⟩
  intro he
  have he' := sub_eq_zero.mp he
  have h₂ := congrArg (fun w => S ρ i j *ᵥ w) he'
  rw [mulVec_smul, mulVec_mulVec, S_sq, one_mulVec] at h₂
  apply hd
  apply smul_left_injective ℝ hv
  dsimp only
  rw [pow_two, mul_smul, h₂, he', one_smul]

/-- The exceptional gap forces an actual eigenvector of the adjacent swap. -/
theorem Joint.unit (e : Joint ρ x v) (h : UnitaryRep ρ) (hij : i.val + 1 = j.val)
    (hd : (x j - x i)^2 = 1) : S ρ i j *ᵥ v = (x j - x i) • v := by
  have hg := e.gap h hij
  have hu := hermitian_pair (h.s i j) v (S ρ i j *ᵥ v)
  rw [mulVec_mulVec, S_sq, one_mulVec] at hu
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  rw [star_sub, star_smul, star_trivial (x j - x i), sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    ← hu, ← hermitian_pair (h.s i j), hg, smul_smul, ← pow_two, hd, one_smul]
  abel

theorem Weight.no_turn (hx : Weight ρ x) (h : UnitaryRep ρ)
    (hij : i.val + 1 = j.val) (hjk : j.val + 1 = k.val)
    (hd : (x j - x i)^2 = 1) : x i ≠ x k := by
  obtain ⟨v,hv,e⟩ := hx
  intro he
  have a := e.unit h hij hd
  have b := e.unit h hjk (by rw [← he, ← neg_sub (x j) (x i), neg_sq, hd])
  have t := congrArg (fun M => M *ᵥ v) (S_braid ρ (show i ≠ j by omega)
    (show j ≠ k by omega) (show i ≠ k by omega))
  simp only [← mulVec_mulVec, a, b, mulVec_smul, smul_smul] at t
  have heq := smul_left_injective ℝ hv t
  rw [← he] at heq
  have hz : x j - x i = 0 := by
    linear_combination -1/2 * heq - (x j - x i) * hd
  rw [hz] at hd
  norm_num at hd

end QuantumSwitch.Young
