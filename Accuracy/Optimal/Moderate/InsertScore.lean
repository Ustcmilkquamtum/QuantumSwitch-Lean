import Accuracy.Optimal.Moderate.Packed

/-! # A row estimate for vectors fixed by their own insertion projection -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

open Gaussian
variable {e : M.Event} {R : ℕ} {a c : ℝ}

theorem Cost.nonneg (h : Cost E e R F a) : 0 ≤ a :=
  nonneg_of_mul_nonneg_right ((weight_nonneg _).trans
    (h 0 (by simp [lengthSq]))) (Real.exp_pos _)

theorem Cost.pack (z : Pair k) {U : Pair k → Flow M C} (ha : 0 ≤ a)
    (h : ∀ l, Cost E e R (U l) a) :
    Cost E e R (Flow.pack z U) ((k : ℝ)^2 * (2*a)) :=
  Cost.finite _ (by positivity) (fun i _ => (h (i,z.2)).unit ref (i,z.1))
    (by simp)

theorem Cost.firstBell [NeZero k] (h : Cost E e R F a) (f : M.Event) (t : Fin n) :
    Cost E e R (Flow.firstBell f t F) ((k : ℝ)^4 * (4*a)) := by
  have ha := h.nonneg
  have he : ‖(k : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos k)
  rw [firstBell_apply,show (k : ℝ)^4 * (4*a) = ((k : ℝ)^2)^2 * (2*(2*a)) by ring]
  apply Cost.smul _ he
  exact Cost.finite _ (by positivity)
    (fun p _ => ((h.gate f t).unit (stored t) p).unit ref p) (by simp [sq])

theorem projection_dual {X L : Type} [Fintype X] (J : Finset L)
    (U V : L → X → ℂ) (h : ∀ i ∈ J, overlap (∑ j ∈ J, U j) (U i) = overlap (V i) (U i)) :
    weight (∑ j ∈ J, U j)^2 ≤ (∑ i ∈ J, weight (V i)) * ∑ i ∈ J, weight (U i) := by
  classical
  let u := fun p : J × X => U p.1 p.2
  let v := fun p : J × X => V p.1 p.2
  have he : overlap v u = weight (∑ j ∈ J, U j) := by
    have ha : overlap v u = ∑ j ∈ J, overlap (V j) (U j) :=
      (Fintype.sum_prod_type _).trans (Finset.sum_attach J (fun i => overlap (V i) (U i)))
    rw [ha,← overlap_self,overlap_sum_right]
    exact Finset.sum_congr rfl fun i hi => (h i hi).symm
  have hh := overlap_sq v u
  rw [he,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),weight_prod v,
    weight_prod u] at hh
  exact hh.trans_eq (congrArg₂ (· * ·) (Finset.sum_attach J (fun i => weight (V i)))
    (Finset.sum_attach J (fun i => weight (U i))))

theorem factor_one [NeZero k] (R : ℕ) : 1 ≤ factor k R := by
  unfold factor
  rw [le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast NeZero.pos k),one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem insert_ineq {f x y z : ℝ} (hf : 1 ≤ f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x^2 ≤ 2 * (f*x + z) * y) :
    x ≤ 2 * (f*y+z) := by
  rcases le_total x y with hxy|hxy
  · nlinarith only [hxy,hx,hy,hz,mul_le_mul_of_nonneg_right hf hy]
  rcases hx.eq_or_lt with he|he
  · nlinarith only [he,hz,hy,mul_le_mul_of_nonneg_right hf hy]
  apply le_of_mul_le_mul_left _ he
  nlinarith only [h,mul_le_mul_of_nonneg_left hxy hz]

theorem insertion [NeZero k] (J : Finset (Fin n)) {U : Fin n → Flow M C}
    (hfix : ∀ s ∈ J, firstBell e s (U s) = U s)
    (hR : k ≤ R) (h : Cost E e R (∑ s ∈ J, U s) a) :
    weight ((∑ s ∈ J, U s) E) ≤
      2 * (factor k R * ∑ s ∈ J, weight (U s E) + n * (Real.exp (-(k : ℝ)) * a)) := by
  let F := ∑ s ∈ J, U s
  have ha := h.nonneg
  refine insert_ineq (factor_one _) (weight_nonneg _)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _) (by positivity) ?_
  have hh := projection_dual J (fun s => U s E)
    (fun s => firstBell e s F E) (fun i hi => by
      rw [← firstBell_adj,hfix _ hi,show F E = ∑ s ∈ J, U s E by simp only [F,Finset.sum_apply]])
  have he : ∑ s ∈ J, U s E = (∑ s ∈ J, U s) E := by rw [Finset.sum_apply]
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (first_score J h hR)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _))

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
