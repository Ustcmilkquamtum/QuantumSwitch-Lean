import Accuracy.Optimal.Moderate.TraceLaw

/-! # Applying a local map to captured input and memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv Function

variable {n k : ℕ} {G : Type}

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  {I : Finset (Fin n)} {t : Fin n}

omit [Fintype B] in
theorem stageX_fibre (t : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Table n k (A × G)) (h : ExceptAt t (Pair k)) (i : Fin k) (z : G) :
    (fun a : Fin k × B => stageX t M u (fill t (a.1,i) h,a.2,z)) =
      M *ᵥ (fun a : Fin k × A => u (fill t (a.1,i) h,a.2,z)) := by
  funext a
  simp only [stageX,fill_self,update_fill,Matrix.mulVec,dotProduct]

theorem stageX_one [DecidableEq A] (t : Fin n) (u : Table n k (A × G)) :
    stageX t 1 u = u := by
  funext ⟨x,a,z⟩
  simp [stageX,Matrix.one_apply,ite_mul]

omit [Fintype D] in
theorem stageX_comp (t : Fin n) (N : Matrix (Fin k × D) (Fin k × B) ℂ)
    (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Table n k (A × G)) :
    stageX t N (stageX t M u) = stageX t (N*M) u := by
  funext ⟨x,b,z⟩
  simp only [stageX,Matrix.mul_apply,update_self,update_idem,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem stageX_sum {R : Type} [Fintype R] (t : Fin n) (M : R → CMatrix (Fin k × A))
    (u : Table n k (A × G)) :
    stageX t (∑ r, M r) u = ∑ r, stageX t (M r) u := by
  funext ⟨x,b,z⟩
  simp only [stageX,Matrix.sum_apply,Finset.sum_mul,Finset.sum_apply]
  rw [Finset.sum_comm]

variable [Fintype G]

def spot (t : Fin n) (h : ExceptAt t (Pair k)) (i : Fin k) (z : G) (u : Table n k (A × G)) :
    Fin k × A → ℂ := fun a => u (fill t (a.1,i) h,a.2,z)

theorem spot_overlap (t : Fin n) (u v : Table n k (A × G)) :
    overlap u v = ∑ h, ∑ i, ∑ z, overlap (spot t h i z u) (spot t h i z v) := by
  rw [sheet_overlap,sum_fill t]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [overlap,Fintype.sum_prod_type,spot,sheet]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem stageX_adjoint (t : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Table n k (A × G)) (v : Table n k (B × G)) :
    overlap v (stageX t M u) = overlap (stageX t Mᴴ v) u := by
  rw [spot_overlap t,spot_overlap t (stageX t Mᴴ v)]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun z _ => by
      unfold spot
      rw [stageX_fibre,stageX_fibre,adjoint_pair]

theorem stageX_bound (t : Fin n) {M : Matrix (Fin k × B) (Fin k × A) ℂ}
    {a : ℝ} (hM : Bound a M) (u : Table n k (A × G)) :
    weight (stageX t M u) ≤ a * weight u := by
  have he {F : Type} [Fintype F] (v : Table n k (F × G)) :
      weight v = ∑ h, ∑ i, ∑ z, weight (spot t h i z v) := by
    apply Complex.ofReal_injective
    simp only [← overlap_self,Complex.ofReal_sum]
    exact spot_overlap t v v
  rw [he,he u]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun z _ => by
      unfold spot
      rw [stageX_fibre]
      exact hM _

theorem stageX_complete {R : Type} [Fintype R] {B : R → Type} [∀ r, Fintype (B r)] (t : Fin n)
    (M : ∀ r, Matrix (Fin k × B r) (Fin k × A) ℂ) (u : Table n k (A × G))
    (hM : stageX t (∑ r, (M r)ᴴ * M r) u = u) :
    ∑ r, weight (stageX t (M r) u) = weight u := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← overlap_self u]
  have h := congrArg (overlap u) hM
  rw [stageX_sum,overlap_sum_right] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← overlap_self,← stageX_comp,stageX_adjoint t (M r)ᴴ,Matrix.conjTranspose_conjTranspose]


end QuantumSwitch.Accuracy.Optimal.Moderate
