import Accuracy.Optimal.Moderate.Fresh
import Accuracy.Optimal.Moderate.SlotFunctional

/-!
# Resolving a decoded pair

The value of a resolved pair is transferred to an external index.  The
slot itself is reset to the same private basis vector in all branches,
so cross overlaps retain coherences in the decoded coordinates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k : ℕ} [NeZero k]

def vacuum (k : ℕ) [NeZero k] : Private k := .inl (0,0,0)

def collapse (G : Geometry k) (d : Bit) (x : Pair k) : CMatrix (Private k) :=
  Matrix.of fun a b => if a = vacuum k then G.decode d x b else 0

theorem collapse_query (G : Geometry k) (p : ℝ) (V : Basis k) (d : Bit) (x : Pair k)
    (a : Private k) :
    changeRecord (T := Wire k) (collapse G d x) (query G.L p V) a =
      if a = vacuum k then exposed p V d x else 0 := by
  by_cases h : a = vacuum k
  · ext y u
    simp only [changeRecord,collapse,Matrix.of_apply,ite_eq_left h,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul]
    exact decode_query G p V d x y u
  · simp [changeRecord,collapse,h]

theorem collapse_gram (G : Geometry k) (p : ℝ) (V : Basis k) (d : Bit) (x y : Pair k) :
    innerStep (T := Wire k) (changeRecord (collapse G d x) (query G.L p V))
        (changeRecord (collapse G d y) (query G.L p V)) =
      (exposed p V d x)ᴴ * exposed p V d y := by
  rw [innerStep,Finset.sum_eq_single_of_mem (vacuum k) (Finset.mem_univ _)]
  · simp only [collapse_query,ite_true]
  · intro a _ ha
    simp [collapse_query,ha]

omit [NeZero k] in
theorem exposed_pair {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (d : Bit) (x y : Pair k)
    (u v : Target k) :
    ((exposed p V d x)ᴴ * exposed p V d y) u v =
      if (u.1 = stage d ∧ x.1 = u.2.2) ∧ (v.1 = stage d ∧ y.1 = v.2.2) ∧
          u.2.1 = v.2.1 ∧ x.2 = y.2
      then (k : ℂ)⁻¹ * (rate p d : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  have he (z w : ℂ) :
      conj (bell k * coeff (rate p d) * z) * (bell k * coeff (rate p d) * w) =
        ((k : ℂ)⁻¹ * (rate p d : ℂ)) * (conj z * w) := by
    rw [map_mul,map_mul,conj_bell,conj_coeff,mul_mul_mul_comm,mul_mul_mul_comm
      (bell k) (coeff (rate p d)),bell_sq,coeff_sq (rate_nonneg hp d)]
  by_cases hx : u.1 = stage d ∧ x.1 = u.2.2
  · by_cases hy : v.1 = stage d ∧ y.1 = v.2.2
    · simp only [Matrix.conjTranspose_apply,show ∀ z : ℂ, star z = conj z from fun _ => rfl,
        exposed,Matrix.of_apply,ite_eq_left hx,ite_eq_left hy,he,← Finset.mul_sum]
      rw [show ∑ z, conj (face V d u.2.1 x.2 z) * face V d v.2.1 y.2 z =
        overlap (face V d u.2.1 x.2) (face V d v.2.1 y.2) from rfl,face_pair]
      simp [hx,hy,mul_ite]
    · simp [exposed,hy]
  · simp [exposed,hx]

def stageProj (k : ℕ) (d : Bit) : CMatrix (Target k) :=
  Matrix.diagonal (fun u => if u.1 = stage d then 1 else 0)

theorem stage_proj_complement (k : ℕ) (d : Bit) :
    (1 - stageProj k d)ᴴ * (1 - stageProj k d) = 1 - stageProj k d := by
  have ha : (stageProj k d)ᴴ = stageProj k d := by
    ext x y
    by_cases h : x = y <;> simp [stageProj,h,Ne.symm,apply_ite star]
  have he : stageProj k d * stageProj k d = stageProj k d := by
    ext x y
    by_cases h : x = y <;> simp [stageProj,h]
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ha,sub_mul,one_mul,mul_sub,
    mul_one,he,sub_self,sub_zero]

theorem exposed_sum {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (d : Bit) :
    ∑ x : Pair k, (exposed p V d x)ᴴ * exposed p V d x =
      (rate p d : ℂ) • stageProj k d := by
  ext ⟨a,b,i⟩ ⟨c,e,j⟩
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  by_cases ha : a = stage d <;> by_cases hc : c = stage d <;>
    by_cases hb : b = e <;> by_cases hi : i = j <;>
    simp [Matrix.sum_apply,exposed_pair hp,Fintype.sum_prod_type,stageProj,
      Matrix.diagonal_apply,ha,hc,hb,hi,ite_and,Ne.symm,eq_comm]
  rw [Finset.sum_comm]
  simp [hk]


end QuantumSwitch.Accuracy.Optimal.Moderate
