import Accuracy.Optimal.Shared.Calibration.Cuts

/-! # Testing maps on unit product vectors -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower Lower.Frame Gaussian

variable {k n : ℕ}

abbrev VecK (k : ℕ) := Vec (Fin k)

def pair (x y : VecK k) : Vec (Pair k) := WithLp.toLp 2 (pairVector x.ofLp y.ofLp)

theorem pair_norm (x y : VecK k) : ‖pair x y‖ = ‖x‖ * ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),pair,← lengthSq_norm,mul_pow,
    show ‖x‖^2 = lengthSq x.ofLp from (lengthSq_norm _).symm,
    show ‖y‖^2 = lengthSq y.ofLp from (lengthSq_norm _).symm]
  simp only [lengthSq,Fintype.sum_prod_type,pairVector,norm_mul,mul_pow,Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem pair_action (P Q : CMatrix (Fin k)) (x y : VecK k) :
    action (P ⊗ₖ Q) (pair x y) = pair (action P x) (action Q y) := by
  ext ⟨i,j⟩
  change ((P ⊗ₖ Q) *ᵥ pairVector x.ofLp y.ofLp) (i,j) =
    (P *ᵥ x.ofLp) i * (Q *ᵥ y.ofLp) j
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pairVector,Matrix.kroneckerMap_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem action_contraction {T : Type} [Fintype T] [DecidableEq T] {A : CMatrix T}
    {x : Vec T} (ha : ‖A‖ ≤ 1) (hx : ‖x‖ ≤ 1) : ‖action A x‖ ≤ 1 :=
  ((action A).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ha)

def CubeBound (M : CMatrix (Pair k)) (r : ℝ) : Prop :=
  ∀ x y u v : VecK k, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    ‖test (pair x y) (pair u v) M‖ ≤ r

variable {M N : CMatrix (Pair k)} {r t : ℝ}

theorem CubeBound.product (h : CubeBound M r) : ProductBound M r := by
  intro x y u v hx hy hu hv
  have hl (z : Fin k → ℂ) (hz : weight z = 1) : ‖(WithLp.toLp 2 z : VecK k)‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,← lengthSq_norm,one_pow]
    exact hz.le
  exact h _ _ _ _ (hl x hx) (hl y hy) (hl u hu) (hl v hv)

theorem CubeBound.mono (h : CubeBound M r) (hr : r ≤ t) : CubeBound M t :=
  fun x y u v hx hy hu hv => (h x y u v hx hy hu hv).trans hr

theorem pair_le {x y : VecK k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖pair x y‖ ≤ 1 := by
  rw [pair_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem CubeBound.op (h : ‖M‖ ≤ r) : CubeBound M r :=
  fun _ _ _ _ hx hy hu hv => (test_bound (pair_le hx hy) (pair_le hu hv) M).trans h

theorem CubeBound.add (h : CubeBound M r) (g : CubeBound N t) : CubeBound (M+N) (r+t) := by
  intro x y u v hx hy hu hv
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (h x y u v hx hy hu hv) (g x y u v hx hy hu hv))

theorem CubeBound.neg (h : CubeBound M r) : CubeBound (-M) r := by
  intro x y u v hx hy hu hv
  rw [map_neg,norm_neg]
  exact h x y u v hx hy hu hv

theorem CubeBound.sum {I : Type} {F : I → CMatrix (Pair k)} {R : I → ℝ}
    (s : Finset I) (h : ∀ i ∈ s, CubeBound (F i) (R i)) :
    CubeBound (∑ i ∈ s, F i) (∑ i ∈ s, R i) := by
  intro x y u v hx hy hu hv
  rw [map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi x y u v hx hy hu hv)

theorem CubeBound.project (h : CubeBound M r) {P Q : CMatrix (Fin k)}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    CubeBound ((P ⊗ₖ Q)*M) r := by
  intro x y u v hx hy hu hv
  have he := test_restrict (pair x y) (pair u v) (P ⊗ₖ Q) M 1
  rw [show (P ⊗ₖ Q)ᴴ = _ from (proj_tensor hp hq).isSelfAdjoint,Matrix.mul_one,
    pair_action,show action (1 : CMatrix (Pair k)) (pair u v) = pair u v by
      rw [action_apply,Matrix.one_mulVec,WithLp.toLp_ofLp]] at he
  rw [he]
  exact h _ _ u v (action_contraction (projection_norm hp) hx)
    (action_contraction (projection_norm hq) hy) hu hv

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
