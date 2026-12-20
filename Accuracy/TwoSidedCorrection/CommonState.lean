import Accuracy.TwoSidedCorrection.CommonProjection
import Accuracy.TwoSidedCorrection.Controlled
import Accuracy.TwoSidedCorrection.OrthogonalNoise

/-!
# The common residual vector on the whole control space

Both logical environments are retained here. The reindexing collects
the remaining systems exactly as in equation (112).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open Finset Ports Program Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T A E : Type} [Fintype T] [Fintype A] [Fintype E]
  [DecidableEq T] [DecidableEq A] [DecidableEq E]
  {k n L : ℕ} {t C : ℝ}

abbrev Hidden (k n : ℕ) (T A E : Type) := Unused k T (T × A) × Late n T E × Early n T E

def collect (k n : ℕ) (T A E : Type) :
    ((Fin 2 × Logical T A E) × Hidden k n T A E) ≃ Fin 2 × Joint k n T A E where
  toFun p := (p.1.1,(p.1.2.1,p.2.1),(p.1.2.2,p.2.2.1),p.2.2.2)
  invFun p := ((p.1,p.2.1.1,p.2.2.1.1),p.2.1.2,p.2.2.1.2,p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def common (n : ℕ) (η : Matrix (Words k T) (Words k T) ℂ)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) (p : Hidden k n T A E) :=
  unusedVector U η p.1 * (earlyVector n V p.2.2 * lateVector n V p.2.1)

def pure (n L : ℕ) (R : Readout T k t C)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  (gate (zeroBranch n R U V) (oneBranch n L R U V)).submatrix (collect k n T A E) id

def ideal (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :=
  gate (zeroOrder U V) (oneOrder U V)

theorem programs_entry (V : Matrix (T × E) T ℂ) (x y : E) (v : Late n T E) (b : Early n T E) :
    programs n V ((x,v),b) y =
      if x = y then earlyVector n V b * lateVector n V v else 0 := by
  rw [programs, Matrix.mul_apply, sum_eq_single_of_mem (x,v) (mem_univ _)]
  · by_cases he : x = y <;> simp [single,he]
  exact fun _ _ hne => by simp [single, Ne.symm hne]

set_option synthInstance.maxSize 4096 in
omit [Fintype A] in
theorem witness_common (η : Matrix (Words k T) (Words k T) ℂ)
    (U : Matrix (T × A) T ℂ) (V : Matrix (T × E) T ℂ) :
    single (Fin 2 × Logical T A E) (common n η U V) =
      (gate (witness n η U V) (witness n η U V)).submatrix (collect k n T A E) id := by
  ext ⟨⟨i,a,e⟩,u,v,b⟩ ⟨j,a',e'⟩
  by_cases hc : i = j <;> by_cases ha : a = a' <;> by_cases he : e = e' <;>
    simp [gate, collect, witness, programs_entry, common, single, hc, ha, he]

variable [Nonempty T] [Nonempty A] [Nonempty E]

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
omit [DecidableEq E] in
theorem common_normalized {η : Matrix (Words k T) (Words k T) ℂ} (hη : (η * ηᴴ).trace = 1)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∑ q, star (common n η U V q) * common n η U V q = 1 := by
  let a := unusedVector U η
  let b := earlyVector n V
  let v := lateVector n V
  have he (u : Unused k T (T × A)) (y : Late n T E) (x : Early n T E) :
      star (common n η U V (u,y,x)) * common n η U V (u,y,x) =
        (star (a u) * a u) * ((star (v y) * v y) * (star (b x) * b x)) := by
    simp only [common, a, b, v, star_mul]
    ring
  have ha : ∑ u, star (a u) * a u = 1 := unused_normalized hu η hη
  have hb : ∑ u, star (b u) * b u = 1 := earlyVector_normalized V hv
  have hv' : ∑ u, star (v u) * v u = 1 := lateVector_normalized V hv
  simp only [Fintype.sum_prod_type, he, ← Finset.mul_sum, ha, hb, hv', mul_one]

omit [Nonempty T] [Nonempty A] [Nonempty E] in
theorem ideal_iso {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (ideal U V)ᴴ * ideal U V = 1 :=
  gate_iso (zeroOrder_iso hu hv) (oneOrder_iso hu hv)

set_option synthInstance.maxSize 4096 in
omit [Nonempty E] in
theorem pure_iso (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (pure n L R U V)ᴴ * pure n L R U V = 1 := by
  rw [pure, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  exact gate_iso (zeroBranch_iso R hu hv) (oneBranch_iso R hL hn hs hu hv)

set_option synthInstance.maxSize 4096 in
theorem common_bound (R : Readout T k (L : ℝ)⁻¹ C) (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card T) L)
    (hs : gramCoefficient (8192 * C ^ 2) * (L : ℝ)⁻¹ ^ 2 ≤ 1 / 2)
    {U : Matrix (T × A) T ℂ} {V : Matrix (T × E) T ℂ} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ‖projected (pure n L R U V) (common n R.η U V) - ideal U V‖ ≤
      readoutCoefficient C * (L : ℝ)⁻¹ ^ 3 := by
  rw [projected, witness_common, pure, conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, gate_adj, gate_mul, projectedZero R hu hv, ideal]
  exact (gate_distance _ _ _).trans (projectedOne_bound R hL hn hs hu hv)

end

end QuantumSwitch.Accuracy.TwoSided.Routing
