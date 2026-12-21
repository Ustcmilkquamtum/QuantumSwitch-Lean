import Accuracy.Optimal.Shared.Calibration.FactorEdge

/-! # Uniform tests for pairs of thin tensor factors -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame Gaussian

variable {k m q : ℕ}

def ThinBound (m : ℕ) (A : CMatrix (Pair k)) (r : ℝ) : Prop :=
  ∀ b d P Q, IsStarProjection P → IsStarProjection Q → P.rank ≤ m → Q.rank ≤ m →
    ‖flank (k:=k) b P * A * flank d Q‖ ≤ r

theorem thin_test {A : CMatrix (Pair k)} {r : ℝ}
    (h : ∀ b d (J L : Matrix (Fin k) (Fin m) ℂ),
       ‖J‖ ≤ 1 → ‖L‖ ≤ 1 → ‖(edge b J)ᴴ * A * edge d L‖ ≤ r) :
    ThinBound m A r := by
  intro b d P Q hp hq hi hj
  obtain ⟨J,rfl,hJ⟩ := thin hp hi
  obtain ⟨L,rfl,hL⟩ := thin hq hj
  have h₁ := (edge_norm b J).trans hJ
  have h₂ := (edge_norm d L).trans hL
  rw [← edge_image,← edge_image,← Matrix.mul_assoc,Matrix.mul_assoc (edge b J) _ A,
    Matrix.mul_assoc (edge b J) _ (edge d L)]
  exact (op_contract_right (adjoint_contract h₂) _).trans
    ((op_contract_left h₁ _).trans (h b d J L hJ hL))

theorem edge_test_gap {A : CMatrix (Pair k)} (ha : ‖A‖ ≤ 1)
    (b d : Bool) (J L U V : Matrix (Fin k) (Fin m) ℂ)
    (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) :
    ‖(edge b J)ᴴ * A * edge d L - (edge b U)ᴴ * A * edge d V‖ ≤ ‖J-U‖ + ‖L-V‖ := by
  have he : (edge b J)ᴴ * A * edge d L - (edge b U)ᴴ * A * edge d V =
      (edge b J - edge b U)ᴴ * A * edge d L +
      (edge b U)ᴴ * A * (edge d L - edge d V) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (op_contract_right ((edge_norm _ _).trans hL) _).trans
      ((op_contract_right ha _).trans ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact edge_gap _ _ _
  · exact (op_contract_left ((op_contract_right ha _).trans
      (adjoint_contract ((edge_norm _ _).trans hU))) _).trans (edge_gap _ _ _)

def netCount (q k m : ℕ) := 2 * ((2*q+1)^(2*k*m) * 9^(2*k*m))

theorem thin_net (k m : ℕ) (hq : 0 < q) :
    ∃ s : Finset (Vec (Pair k)), s.card ≤ netCount q k m ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧
      ∀ (A : CMatrix (Pair k)) (r : ℝ), 0 ≤ r → ‖A‖ ≤ 1 →
      (∀ x ∈ s, ∀ y ∈ s, ‖test x y A‖ ≤ r) →
        ThinBound m A (2*r + 2*(q:ℝ)⁻¹) := by
  classical
  let X := Matrix (Fin k) (Fin m) ℂ
  have hd : Module.finrank ℝ X = 2*k*m := by
    rw [Module.finrank_matrix,Complex.finrank_real_complex,Fintype.card_fin,Fintype.card_fin]
    ring
  obtain ⟨t,ht,hu,hc⟩ := net {J : X | ‖J‖ ≤ 1} (fun _ h => h) hq
  rw [hd] at ht
  obtain ⟨s,hs⟩ := sphere_net (Fin m × Fin k) (by decide : 0 < 4)
  have hcard : s.card ≤ 9^(2*k*m) := by
    simpa [Fintype.card_prod,mul_assoc,mul_left_comm,mul_comm] using hs.size
  let f := fun z : Bool × X × Vec (Fin m × Fin k) => action (edge z.1 z.2.1) z.2.2
  let w := (Finset.univ ×ˢ t ×ˢ s).image f
  refine ⟨w,?_,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht hcard)
  · intro x hx
    obtain ⟨⟨b,J,v⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hJ,hv⟩ := Finset.mem_product.mp (Finset.mem_product.mp hz).2
    refine ((action (edge b J)).le_opNorm v).trans ?_
    rw [hs.unit v hv,mul_one]
    exact (edge_norm b J).trans (hu J hJ)
  intro A r hr ha h
  apply thin_test
  intro b d J L hJ hL
  obtain ⟨U,hU,hi⟩ := hc J hJ
  obtain ⟨V,hV,hj⟩ := hc L hL
  have hb : ‖(edge b U)ᴴ * A * edge d V‖ ≤ 2*r := by
    refine net_bilinear hs hs (action _) hr ?_
    intro x hx y hy
    rw [← test_inner,test_restrict]
    exact h _ (Finset.mem_image.mpr ⟨(b,U,x),by simp [hU,hx],rfl⟩) _
      (Finset.mem_image.mpr ⟨(d,V,y),by simp [hV,hy],rfl⟩)
  refine (norm_le_norm_sub_add _ ((edge b U)ᴴ * A * edge d V)).trans ?_
  rw [add_comm]
  exact add_le_add hb ((edge_test_gap ha _ _ _ _ _ _ hL (hu U hU)).trans
    ((add_le_add hi hj).trans_eq (two_mul _).symm))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
