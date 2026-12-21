import Accuracy.Optimal.Moderate.PinLinks

/-! # A uniform bound per insertion, independent of the number of prior marks -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

theorem paired_sum_sq {L A B : Type} [Fintype A] [Fintype B] (I : Finset L)
    (U V : L → B → A → ℂ) :
    ‖∑ i ∈ I, ∑ j, overlap (U i j) (V i j)‖^2 ≤
      (∑ i ∈ I, ∑ j, weight (U i j)) * ∑ i ∈ I, ∑ j, weight (V i j) := by
  classical
  let u (p : I × B × A) := U p.1 p.2.1 p.2.2
  let v (p : I × B × A) := V p.1 p.2.1 p.2.2
  have ha : overlap u v = ∑ i ∈ I, ∑ j, overlap (U i j) (V i j) := by
    rw [overlap,Fintype.sum_prod_type,← Finset.sum_attach I (fun i => ∑ j, overlap (U i j) (V i j))]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hw (F : L → B → A → ℂ) :
      weight (fun p : I × B × A => F p.1 p.2.1 p.2.2) = ∑ i ∈ I, ∑ j, weight (F i j) := by
    rw [weight,Fintype.sum_prod_type,← Finset.sum_attach I (fun i => ∑ j, weight (F i j))]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [← ha,← hw,← hw]
  exact overlap_sq u v

def stepCost (k : ℕ) (r : Bit → ℕ) :=
  (8*k:ℝ)^2 * (rowRate k (r 0) * rowRate k (r 1))

theorem stepCost_nonneg (k : ℕ) (r : Bit → ℕ) : 0 ≤ stepCost k r :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (rowRate_nonneg _ _) (rowRate_nonneg _ _))

theorem Letter.product (D : Letter) (f : Bit → ℝ) :
    f D.dst * f D.src = f 0 * f 1 := by
  rcases D with ⟨a,b⟩
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl|rfl <;>
    cases b <;> first | rfl | exact mul_comm _ _

variable [Fintype G] [NeZero k]

theorem inked_pair_sq (D : Letter) (hr : ∀ i, 0 < r i) (hu : Stable 1 r u) (hv : Stable 0 r v) :
    ‖overlap u (push (D.inked X Y) v)‖^2 ≤ stepCost k r * weight u * weight v := by
  let I := D.slots X Y
  let U := pinLinks 1 D.dst (!D.adj) u
  let V := D.pulled v
  have hh : overlap u (push (D.inked X Y) v) =
      (8*k:ℂ) * ∑ t ∈ I, ∑ c, overlap (U t c) (V t c) := by
    rw [push_inked,overlap_sum_right,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cloud_overlap,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => imprint_pair D t u v c
  have hu' := hu.pin_cost D.dst (hr _) (!D.adj) I
  have hv' := hv.pin_cost D.src (hr _) D.adj I
  have hv'' : ∑ t ∈ I, ∑ c, weight (V t c) ≤ rowRate k (r D.src) * weight v := by
    simp only [V,pulled_weight]
    exact hv'
  rw [hh,norm_mul,mul_pow,norm_mul,Complex.norm_natCast,show ‖(8:ℂ)‖ = 8 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((paired_sum_sq I U V).trans
    (mul_le_mul hu' hv'' (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => weight_nonneg _)
        (mul_nonneg (rowRate_nonneg _ _) (weight_nonneg _)))) (sq_nonneg (8*k:ℝ))).trans_eq ?_
  rw [stepCost,← D.product (fun i => rowRate k (r i))]
  ring

theorem inked_screened_cost (D : Letter) (hr : ∀ i, 0 < r i) (hv : Stable 0 r v) :
    weight (screened 1 r (push (D.inked X Y) v)) ≤ stepCost k r * weight v := by
  let z := push (D.inked X Y) v
  let y := screened 1 r z
  have h := inked_pair_sq (X := X) (Y := Y) D hr (stable_screened 1 r z) hv
  have he : overlap y z = (weight y : ℂ) := by
    rw [← (screened_projector 1 r).adjoint,(screened_projector 1 r).expectation]
  change ‖overlap y z‖^2 ≤ stepCost k r * weight y * weight v at h
  rw [he,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _)] at h
  change weight y ≤ _
  by_cases hp : 0 < weight y
  · apply le_of_mul_le_mul_left _ hp
    linarith
  exact (le_of_not_gt hp).trans (mul_nonneg (stepCost_nonneg _ _) (weight_nonneg _))


end QuantumSwitch.Accuracy.Optimal.Moderate
