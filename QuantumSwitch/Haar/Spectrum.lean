import QuantumSwitch.Haar.Sweep

/-! # Diagonalizing the replacement operator before taking the polynomial image -/

open QIT Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Haar

variable {A : Type} [Fintype A] [DecidableEq A]

theorem unitary_induction {P : (A → ℂ) → Prop} (U : Matrix.unitaryGroup A ℂ)
    (hz : P 0) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (c : ℂ) v, P v → P (c • v)) (hu : ∀ i, P (U.val.col i)) (v : A → ℂ) :
    P v := by
  let w := U.valᴴ *ᵥ v
  have he : ∑ i, w i • U.val.col i = v := by
    have hh : U.val *ᵥ w = v := by
      unfold w
      rw [mulVec_mulVec,
        show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property,one_mulVec]
    refine Eq.trans ?_ hh
    funext j
    simp [Finset.sum_apply,mulVec,dotProduct,mul_comm]
  rw [← he]
  exact sum_induction _ P ha hz (fun i _ => hs _ _ (hu i))

theorem coordinate_induction {P : (A → ℂ) → Prop}
    (hz : P 0) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (c : ℂ) v, P v → P (c • v)) (hu : ∀ i, P (Pi.single i 1)) (v : A → ℂ) :
    P v := by
  apply unitary_induction 1 hz ha hs _ v
  intro i
  change P ((1 : Matrix A A ℂ).col i)
  rw [show (1 : Matrix A A ℂ).col i = Pi.single i 1 by
    funext j; simp [Matrix.col,Matrix.one_apply,Pi.single_apply]]
  exact hu i

theorem positive_induction {P : (A → ℂ) → Prop} {M : CMatrix A} (hm : M.PosSemidef)
    (hz : P 0) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (c : ℂ) v, P v → P (c • v))
    (he : ∀ (i : A), ∀ v, M *ᵥ v = (hm.isHermitian.eigenvalues i : ℂ) • v → P v) (v : A → ℂ) :
    P v := by
  let h := hm.isHermitian
  apply unitary_induction h.eigenvectorUnitary hz ha hs _ v
  intro i
  rw [h.eigenvectorUnitary_col_eq]
  refine he i _ ?_
  rw [h.mulVec_eigenvectorBasis]
  ext j
  simp [Complex.real_smul]

variable {E K : Type} [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] {m : ℕ}

theorem sweep_packet (a : Fin m → E) (v : Labels K m → ℂ) :
    sweep (packet a v) = packet a (replacement K m *ᵥ v) := by
  refine coordinate_induction
    (P := fun v => sweep (packet a v) = packet a (replacement K m *ᵥ v)) ?_ ?_ ?_ ?_ v
  · ext i; simp [sweep]
  · intro x y hx hy
    rw [map_add,mulVec_add,map_add,← hx,← hy]
    ext i
    simp [sweep,sum_add_distrib]
  · intro c x hx
    rw [map_smul,mulVec_smul,map_smul,← hx]
    ext i
    simp [sweep,smul_sum]
  rintro ⟨i,b⟩
  rw [mulVec_single_one]
  funext u
  change _ = packet a (fun t => replacement K m t (i,b)) u
  rw [packet_column,sweep]
  simp only [packet_single,apply_ite (R u _),map_zero,sum_ite_eq',mem_univ,ite_true]
  exact R_mon _ _ _ _

end QuantumSwitch.Haar
