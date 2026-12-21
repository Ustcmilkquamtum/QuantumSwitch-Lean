import Accuracy.Optimal.Shared.Value

/-!
# Occupation of a single direction

The expansion resolves precisely which sites are in a specified
one-dimensional subspace. It applies also to the zero subspace.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {n R : ℕ}

omit [Fintype T] in
theorem masked_smul (s : Finset (Fin n)) (a : ℝ) (A : CMatrix T) :
    masked s (a • A) = a^s.card • masked s A := by
  ext x y
  rw [masked_entry,Matrix.smul_apply,masked_entry]
  simp only [Matrix.smul_apply,Complex.real_smul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_coe,Complex.ofReal_pow,mul_assoc]

theorem wordPower_add (n : ℕ) (P Q : CMatrix T) :
    wordPower n (P+Q) = ∑ s : Finset (Fin n), masked s P * masked sᶜ Q := by
  ext x y
  rw [wordPower,Words.tensor_entry,Matrix.sum_apply]
  simp only [Matrix.add_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [masked_mul_compl,Words.tensor_entry,← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_compl.mp hi)]

theorem wordPower_affine (n : ℕ) (P Q : CMatrix T) (a : ℝ) :
    wordPower n (a • P + Q) =
      ∑ s : Finset (Fin n), a^s.card • (masked s P * masked sᶜ Q) := by
  simp only [wordPower_add,masked_smul,Matrix.smul_mul]

theorem masked_proj (s : Finset (Fin n)) {P : CMatrix T} (hp : IsStarProjection P) :
    IsStarProjection (masked s P) := by
  refine ⟨?_,?_⟩
  · change masked s P * masked s P = _
    rw [masked_mul,hp.isIdempotentElem.eq]
  · change (masked s P)ᴴ = _
    rw [masked_adjoint,show Pᴴ = P from hp.isSelfAdjoint]

def occupation (s : Finset (Fin n)) (P : CMatrix T) : CMatrix (Words n T) :=
  masked s P * masked sᶜ (1-P)

theorem occupation_proj (s : Finset (Fin n)) {P : CMatrix T} (hp : IsStarProjection P) :
    IsStarProjection (occupation s P) :=
  (masked_proj s hp).mul (masked_proj sᶜ hp.one_sub)
    (masked_disjoint disjoint_compl_right _ _)

theorem occupation_sum (n : ℕ) (P : CMatrix T) :
    ∑ s : Finset (Fin n), occupation s P = 1 := by
  rw [← show wordPower n (1 : CMatrix T) = _ from wordPower_one n,
    ← add_sub_cancel P (1 : CMatrix T),wordPower_add]
  rfl

theorem cut_masked_zero (s : Finset (Fin n)) (hs : R ≤ s.card)
    (hr : 0 < R) (v : T → ℂ) :
    masked s (ray v) * rowCut T n (R-1) = 0 := by
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hs
  have he : subsetSym (wires T n) t * subsetSym (wires T n) s =
      subsetSym (wires T n) s := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    apply subsetSym_fixed
    exact fun i hi j hj hh => subsetSym_symmetric _ _ _ i (ht hi) j (ht hj) hh
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,subsetSym_adjoint (wires_unitary T n),
    subsetSym_adjoint (wires_unitary T n)] at hh
  have hc : removeRow s v * rowCut T n (R-1) = 0 := by
    rw [← removeRow_sym s v,← hh,Matrix.mul_assoc _ (subsetSym _ _ * _),
      Matrix.mul_assoc,subsetSym_cut_zero t htc hr,Matrix.mul_zero,Matrix.mul_zero]
  rw [← removeRow_effect,Matrix.mul_assoc,hc,Matrix.mul_zero]

theorem occupation_cut_zero (s : Finset (Fin n)) (hs : R ≤ s.card)
    (hr : 0 < R) (v : T → ℂ) :
    occupation s (axis v) * rowCut T n (R-1) = 0 := by
  rw [occupation,(masked_disjoint disjoint_compl_right _ _).eq,
    Matrix.mul_assoc,axis,masked_smul,Matrix.smul_mul,cut_masked_zero s hs hr v,
    smul_zero,Matrix.mul_zero]

end QuantumSwitch.Accuracy.Optimal.Shared
