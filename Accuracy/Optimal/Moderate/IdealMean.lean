import Accuracy.Optimal.Moderate.Overlaps

/-! # Ideal and actual values of the visible interference observable -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

def benchmark (k : ℕ) (p α : ℝ) (x : Draw k) : ℂ :=
  (p : ℂ) * (α:ℂ)^2 * ((k:ℂ)⁻¹)^3 * ((∏ j, weight (coord x j) : ℝ) : ℂ)

def visible (x : Draw k) (F : Readings k n) :=
  against (tester x) (fun m u => F m u (emptyTape k n))

theorem cross_component [NeZero k] (hp : 0 ≤ p) (hA : A.G.Z = overA α x)
    (hB : B.G.Z = overB α x) (m u : Pair k) :
    tester x m u * cross (ideal p A B) A.V B.V m u =
      (p:ℂ) * (α:ℂ)^2 * ((k:ℂ)⁻¹)^3 * (weight (coord x 0) : ℂ) *
        ((conj (coord x 1 m) * coord x 1 m) * (conj (coord x 2 u) * coord x 2 u)) := by
  rw [cross_ideal hp,hA,hB,← overlap_self,overlap,Fintype.sum_prod_type]
  simp only [overA,overB,tester,Matrix.of_apply,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ideal_value [NeZero k] (hp : 0 ≤ p) (hA : A.G.Z = overA α x)
    (hB : B.G.Z = overB α x) :
    against (tester x) (cross (ideal p A B) A.V B.V) = benchmark k p α x := by
  let c := (p:ℂ) * (α:ℂ)^2 * ((k:ℂ)⁻¹)^3 * (weight (coord x 0) : ℂ)
  have he : against (tester x) (cross (ideal p A B) A.V B.V) =
      c * (overlap (coord x 1) (coord x 1) * overlap (coord x 2) (coord x 2)) := by
    simp only [against,cross_component hp hA hB,overlap,Finset.sum_mul,Finset.mul_sum,c]
    rw [Finset.sum_comm]
  rw [he,overlap_self,overlap_self,benchmark,Fin.prod_univ_three]
  simp only [Complex.ofReal_mul,c]
  ring

theorem visible_error [NeZero k] (hc : Correct D hp hu A B ε) (hx : Good x)
    (hA : A.G.Z = overA α x) (hB : B.G.Z = overB α x) :
    ‖visible x (readings D p A B) - benchmark k p α x‖ ≤ C^2 * (4*ε) := by
  have he := hc.visible (R := C^2) (by norm_num [C]) hx.tester_bound
  rw [ideal_value hp hA hB] at he
  simp only [against,exposed_visible] at he
  exact he

theorem benchmark_continuous (k : ℕ) (p α : ℝ) : Continuous (benchmark k p α) := by
  unfold benchmark weight coord
  fun_prop

theorem benchmark_mean [NeZero k] (law : Law k) (hk : 200 ≤ k) (hp : 0 ≤ p) (α : ℝ) :
    p * α^2 / 8 ≤ (law.mean (benchmark k p α)).re := by
  have he := law.ideal hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [show benchmark k p α = fun x => ((p * α^2 * ((k:ℝ)⁻¹)^3 : ℝ) : ℂ) *
      ((∏ j, weight (coord x j) : ℝ) : ℂ) by
        funext x; simp [benchmark]]
  rw [law.mean_const_mul,Complex.re_ofReal_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_of_eq
  field_simp


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
