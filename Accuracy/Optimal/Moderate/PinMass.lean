import Accuracy.Optimal.Moderate.PinBlock

/-! # Explicit amplitudes of the unconditioned marked array -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {A : Type} {t s : Fin n} {C : Protocol k n}
  {M : Machine k n} {D : Fin n → Geometry k}


variable [NeZero k]

theorem pin_block (M : Machine k n) (D : Fin n → Geometry k) (h : t ≠ s)
    (m l q : Pair k) (v : State C) :
    let U := startRead M D t s v
    overlap U (blockEdit C t s m l q U) =
      (16 : ℂ)⁻¹ * overlap (joinEntry D t s m.1 l.1 q.1 v) (joinEntry D t s m.2 l.2 q.2 v) := by
  intro U
  have hd (V : Batch C (M.Memory M.start)) :
      overlap U V = ∑ z, ∑ a, overlap (entry U z a) (entry V z a) := by
    rw [sheet_overlap]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  let z := point t s (m.1,l.1) (l.1,q.1)
  rw [hd,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem M.initial (Finset.mem_univ _)]
    · have he : update (update z t (m.2,l.2)) s (l.2,q.2) =
          point t s (m.2,l.2) (l.2,q.2) := by
        simp [z,point,update_comm h.symm]
      have hz : z t = (m.1,l.1) := point_left _ _ _ _
      have ha : z s = (l.1,q.1) := point_right h _ _
      have hb : vacantPair t s z = 0 := point_clear h _ _
      rw [block_entry h,hz,ha,ite_eq_left (by simp),he,start_entry _ _ _ _ h,
        start_entry _ _ _ _ h]
      simp only [hb,hz,ha,point_left,point_right h,point_clear h,ite_true,and_self,
        map_smul,overlap_smul_right,overlap_smul_left]
      rw [← mul_assoc,show (4:ℂ)⁻¹ * conj (4:ℂ)⁻¹ = 16⁻¹ by rw [map_inv₀,map_ofNat]; norm_num]
      exact congrArg ((16 : ℂ)⁻¹ * ·) (observe_pin _ _ m q)
    · intro a _ ha
      rw [start_entry _ _ _ _ h]
      simp [ha]
  · intro w _ hw
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [block_entry h,start_entry _ _ _ _ h]
    split_ifs with he hg
    · exact (hw (point_unique he.1 hg.1 hg.2)).elim
    all_goals simp

omit [NeZero k] in
theorem pair_triple {Z : Type} [AddCommMonoid Z]
    (f : Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → Z) :
    (∑ m : Pair k, ∑ l : Pair k, ∑ q : Pair k, f m.1 l.1 q.1 m.2 l.2 q.2) =
      ∑ i, ∑ x, ∑ o, ∑ j, ∑ y, ∑ a, f i x o j y a := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem raw_weight (M : Machine k n) (D : Fin n → Geometry k) (h : t ≠ s) (v : State C) :
    Ensemble.rawScore M D t s v = (16 : ℝ)⁻¹ * weight (contraction D t s v) := by
  apply Complex.ofReal_injective
  change (weight (three C t s (startRead M D t s v)) : ℂ) = _
  rw [Complex.ofReal_mul,← overlap_self (contraction D t s v),contraction_pair,three_overlap h,block_weight]
  simp only [pin_block M D h,← Finset.mul_sum]
  rw [mul_left_comm]
  rw [Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact congrArg (fun w => (16:ℂ)⁻¹ * (((k:ℂ)⁻¹)^3 * w)) (pair_triple (fun i x o j y a =>
    overlap (joinEntry D t s i x o v) (joinEntry D t s j y a v)))


end QuantumSwitch.Accuracy.Optimal.Moderate
