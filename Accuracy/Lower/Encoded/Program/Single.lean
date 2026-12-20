import Accuracy.Lower.Encoded.Program.Reindex
import Accuracy.Lower.Encoded.Program.Filtered

/-!
# Single-word contraction with a common unused-port register
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}

def basic (T : Type) [Fintype T] [DecidableEq T] (m : ℕ)
    (i : Tag T m) : Matrix T (T × ListReg T m) ℂ :=
  Matrix.of fun y x =>
    if (x.2 i.1 = (x.1,y) ∧ restrict (T × T) i.1 x.2 = i.2) then 1 else 0

omit [Nonempty T] in
theorem basic_fill (i : Fin m) (u v : Rest (T × T) i) (p : T × T) (x y : T) :
    basic T m ⟨i,u⟩ y (x,Bell.fill (T × T) i p v) =
      if v = u then (Matrix.single p.2 p.1 1 : CMatrix T) y x else 0 := by
  by_cases h : v = u
  · simp [basic,Matrix.single_apply,h,Prod.ext_iff,eq_comm,and_comm]
  · simp [basic,h]

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem regroup_match (i : Tag T m) (y x : T) (w : ListReg T m) :
    (w i.1 = (x,y) ∧ restrict (T × T) i.1 w = i.2) ↔
      ((x = ((splitReg T m w).1 i.1) ∧
        restrict T i.1 (splitReg T m w).1 = (finalReg T m (i,y)).1.2) ∧
      (finalReg T m (i,y)).2 = (splitReg T m w).2) := by
  rcases i with ⟨i,u⟩
  change (w i = (x,y) ∧ restrict (T × T) i w = u) ↔
    ((x = (w i).1 ∧ (fun j : {j : Fin m // j ≠ i} => (w j).1) = (fun j => (u j).1)) ∧
      Bell.fill T i y (fun j => (u j).2) = fun j => (w j).2)
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨⟨by simp [h],rfl⟩,?_⟩
    funext j
    by_cases hj : j = i
    · simp [hj,h]
    · rw [Bell.fill_other _ _ _ _ hj]
      rfl
  · rintro ⟨⟨hx,hu⟩,hv⟩
    refine ⟨Prod.ext hx.symm ?_,?_⟩
    · simpa only [Bell.fill_self] using (congrFun hv i).symm
    · funext j
      refine Prod.ext (congrFun hu j) ?_
      simpa only [Bell.fill_other _ _ _ _ j.2] using! (congrFun hv j.val).symm

theorem stack_basic :
    stack (basic T m) = (Real.sqrt (Fintype.card T) : ℂ) •
      (contraction T m ⊗ₖ (1 : CMatrix (Words m T))).submatrix
        (finalReg T m) (initial T m) := by
  ext ⟨i,y⟩ ⟨x,w⟩
  have hn : (Real.sqrt (Fintype.card T) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [stack,basic,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Matrix.kroneckerMap_apply,contraction,Matrix.conjTranspose_apply,
    J_entry,Matrix.one_apply]
  have he (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1:ℂ) else 0) = (Real.sqrt (Fintype.card T) : ℂ) *
        (star (if p then (Real.sqrt (Fintype.card T) : ℂ)⁻¹ else 0) *
          (if q then 1 else 0)) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,hn]
  refine Eq.trans ?_ (@he _ _ _ _)
  exact if_congr (regroup_match i y x w) rfl rfl

theorem basic_filtered_bound (Q : CMatrix (Words m T)) {a : ℝ}
    (h : Bound a (contraction T m * ((1 : CMatrix T) ⊗ₖ Q))) :
    Limited ((Fintype.card T : ℝ)*a) (filtered (basic T m) (projector Q)) := by
  have he : stack (filtered (basic T m) (projector Q)) =
      stack (basic T m) * ((1 : CMatrix T) ⊗ₖ projector Q) := rfl
  have hs : Bound ((Fintype.card T : ℝ)*a)
      (stack (filtered (basic T m) (projector Q))) := by
    rw [he,stack_basic,initial_projector,Matrix.smul_mul,Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have hl := ((h.tensor_right (Z := Words m T)).permute (initial T m)
      (finalReg T m)).scalar (Real.sqrt (Fintype.card T) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)] at hl
    exact hl
  intro v
  have hr := hs v
  rw [weight_prod] at hr
  exact hr

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
