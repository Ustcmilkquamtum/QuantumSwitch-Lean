import QuantumSwitch.Haar.Dual.Columns

/-!
# Changing between polynomial and symmetric tensor coefficients
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
  {n : ℕ} (ι : K ↪ T)

omit [Fintype K] [DecidableEq K] in
theorem raw {p : Poly T K} (hp : p.IsHomogeneous n) :
    ∃ M : CMatrix (Words n T), Columns ι M ∧ coeff (rep n) M = evaluate ι p := by
  refine mon_induction (P := fun q => ∃ M : CMatrix (Words n T),
    Columns ι M ∧ coeff (rep n) M = evaluate ι q) ?_ ?_ ?_ ?_ hp
  · refine ⟨0,fun _ _ _ => rfl,?_⟩
    funext U
    simp [coeff, evaluate]
  · rintro p q ⟨M,hM,e⟩ ⟨N,hN,f⟩
    refine ⟨M+N,fun x y h => by rw [Matrix.add_apply, hM x y h, hN x y h, zero_add],?_⟩
    funext U
    have he := congrFun e U
    have hf := congrFun f U
    change (Mᴴ * rep n U).trace = _ at he
    change (Nᴴ * rep n U).trace = _ at hf
    simp only [coeff, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
      he, hf, evaluate, map_add]
  · rintro c p ⟨M,hM,e⟩
    refine ⟨conj c • M,fun x y h => by rw [Matrix.smul_apply, hM x y h, smul_zero],?_⟩
    funext U
    have he : (Mᴴ * rep n U).trace = evaluate ι p U := congrFun e U
    simp only [coeff, Matrix.conjTranspose_smul, Complex.star_def, starRingEnd_self_apply,
      Matrix.smul_mul, Matrix.trace_smul, he, evaluate, map_smul]
  · intro x y
    refine ⟨Matrix.single x (ι ∘ y) 1,?_,?_⟩
    · intro a b h
      have hb : ι ∘ y ≠ b := fun e => h ⟨y,e⟩
      simp [hb]
    · funext U
      simp [coeff, Matrix.conjTranspose_single, Matrix.trace_single_mul, evaluate, mon,
        rep_apply, value_X, cols]

omit [Fintype K] [DecidableEq K] in
theorem symmetric_tensor {p : Poly T K} (hp : p.IsHomogeneous n) :
    ∃ M : CMatrix (Words n T), Columns ι M ∧ Symmetric M ∧
      coeff (rep n) M = evaluate ι p := by
  obtain ⟨M,hM,e⟩ := raw ι hp
  exact ⟨average M,hM.average ι,average_symmetric M,(coeff_average M).trans e⟩

omit [DecidableEq K] in
theorem Columns.polynomial {M : CMatrix (Words n T)} (h : Columns ι M) :
    ∃ p : Poly T K, p.IsHomogeneous n ∧ coeff (rep n) M = evaluate ι p := by
  let L := (M * includeWord ι n)ᴴ
  refine ⟨∑ a, monC a (fun z => L z a),
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun _ _ => monC_homogeneous _ _),?_⟩
  have he : Mᴴ = includeWord ι n * L := by
    have f := congrArg Matrix.conjTranspose (h.expand ι)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at f
    exact f
  funext U
  rw [coeff, he, Matrix.trace_mul_cycle]
  change _ = MvPolynomial.eval _ _
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  have he' := include_evaluation ι a (fun z => L z a) U
  rw [mulVec_mulVec] at he'
  exact he'.symm

end QuantumSwitch.Haar.Dual
