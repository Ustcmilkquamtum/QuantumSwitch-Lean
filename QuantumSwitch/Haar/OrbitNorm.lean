import QuantumSwitch.Haar.InputOrbit

/-!
# A common bound for the product map under all input rotations

Taking the norm of a continuous function on the compact pair of unitary
groups gives a measurable supremum, including at singular matrices.
-/

open QIT Finset Matrix MeasureTheory MvPolynomial QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

abbrev Inputs (K R : Type) := StiefelArray K R × StiefelArray K R
abbrev Bundle (K R : Type) := Matrix (K × K) (R × R) ℂ

omit [Fintype R] [DecidableEq K] [DecidableEq R] in
theorem productMap_continuous : Continuous
    (fun P : Inputs K R => productMap P.1 P.2) := by
  apply continuous_matrix
  intro p t
  simp only [productMap,opBlock,Matrix.of_apply,Matrix.mul_apply]
  exact continuous_finsetSum _ fun c _ =>
    (continuous_snd.matrix_elem _ _).mul (continuous_fst.matrix_elem _ _)

def inputs (P : Inputs K R) (U : Pairs K) : Inputs K R :=
  (P.1 * U.1.val, P.2 * U.2.val)

omit [Fintype R] [DecidableEq R] in
theorem inputs_continuous : Continuous (Function.uncurry (inputs (K := K) (R := R))) :=
  Continuous.prodMk
    ((continuous_fst.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    ((continuous_snd.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

def productOrbit : C(Inputs K R,C(Pairs K, Bundle K R)) :=
  (⟨fun z => productMap (inputs z.1 z.2).1 (inputs z.1 z.2).2,
    productMap_continuous.comp inputs_continuous⟩ : C(Inputs K R × Pairs K, Bundle K R)).curry

variable [Nonempty K]

def cap (W V : StiefelArray K R) : ℝ := ‖productOrbit (W,V)‖^2

theorem cap_continuous : Continuous (Function.uncurry (cap (K := K) (R := R))) :=
  productOrbit.continuous.norm.pow 2

theorem cap_nonneg (W V : StiefelArray K R) : 0 ≤ cap W V := sq_nonneg _

theorem cap_lower (W V : StiefelArray K R) (U : Pairs K) :
    ‖productMap (W * U.1.val) (V * U.2.val)‖^2 ≤ cap W V :=
  pow_le_pow_left₀ (norm_nonneg _) ((productOrbit (W,V)).norm_coe_le_norm U) 2

theorem cap_le {W V : StiefelArray K R} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ U : Pairs K, ‖productMap (W * U.1.val) (V * U.2.val)‖^2 ≤ c) : cap W V ≤ c :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousMap.norm_le (productOrbit (W,V)) (Real.sqrt_nonneg c)).mpr
      (fun U => Real.le_sqrt_of_sq_le (h U))) 2).trans_eq (Real.sq_sqrt hc)

omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] [Nonempty K] in
theorem bvalue_continuous (p : BiPoly (K × R) K) :
    Continuous (fun P : Inputs K R => bvalue P.1 P.2 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [bvalue]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul]
    refine hp.mul ?_
    cases x with
    | inl x =>
      simp only [bvalue_left]
      exact continuous_fst.matrix_elem _ _
    | inr y =>
      simp only [bvalue_right]
      exact continuous_snd.matrix_elem _ _

variable {I : Type} [Fintype I]

def ketMass (F : I → Coeffs K R) (W V : StiefelArray K R) : ℝ :=
  ∑ t, lengthSq (ket W V (F t))

def productMass (F : I → Coeffs K R) (W V : StiefelArray K R) : ℝ :=
  ∑ t, lengthSq ((productMap W V)ᴴ *ᵥ ket W V (F t))

omit [Nonempty K] [DecidableEq K] [DecidableEq R] in
theorem productMass_continuous (F : I → Coeffs K R) :
    Continuous (Function.uncurry (productMass F)) := by
  unfold Function.uncurry productMass lengthSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun r _ => ?_
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,ket]
  exact (continuous_finsetSum _ fun k _ =>
    (productMap_continuous.matrix_elem _ _).star.mul (bvalue_continuous _)).norm.pow _

theorem productMass_le (F : I → Coeffs K R) (W V : StiefelArray K R) (U : Pairs K) :
    productMass F (W * U.1.val) (V * U.2.val) ≤
      cap W V * ketMass F (W * U.1.val) (V * U.2.val) := by
  unfold productMass ketMass
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => (lengthSq_mv _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right (cap_lower W V U) (lengthSq_nonneg _)

end QuantumSwitch.Haar
