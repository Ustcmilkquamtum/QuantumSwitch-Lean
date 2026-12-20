import Accuracy.Allocation.Factorial.Histories
import Accuracy.Allocation.Physical.Moments

/-! # Three physical moments evaluated by counting forced erasures -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register} {M N : ℕ}
    {C : Layout I T} {c : SwitchCircuit T M N} {Z : CMatrix (Pair I)}
    {p : ℝ} {G : Tracks I T}

omit [DecidableEq I] in
theorem weighted_average {J : Type} [Fintype J] (f : J → I → ℝ) (w : J → ℝ)
    {B : ℝ} (h : ∀ i, ∑ j, w j * f j i ≤ B) :
    ∑ j, w j * ((Fintype.card I:ℝ)⁻¹ * ∑ i, f j i) ≤ B := by
  have he := total_avg (fun j i => w j * f j i) h
  simpa only [Finset.mul_sum,mul_left_comm] using he

theorem raw_at_cut (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) (hm : M*p ≤ dim I)
    (b : Color) (x y d : T) :
    ∑ j, (1 + ((archive G).m j:ℝ)/dim I)^2 *
      mass (raw (record G Z) j (Matrix.single y d 1) b x) ≤ 5 * (N:ℝ) := by
  refine le_trans ?_ (history_square (resetK y) b x Z hG hp hp' hz
    (reset_tp y) (dim_one I) hm)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => mass_nonneg (raw (record G Z) j (resetK y i) b x))
      (Finset.mem_univ d)) (sq_nonneg _)

theorem flag_at_cut (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) (hm : M*p ≤ dim I)
    (b e : Color) (x y : T) :
    ∑ j, (1 + ((archive G).m j:ℝ)/dim I)^2 *
      (∑ i, mass (raw (record G Z) j (Matrix.single y (C.E e i) 1) b x)) ≤ 5 * (N:ℝ) := by
  refine le_trans ?_ (history_square (resetK y) b x Z hG hp hp' hz
    (reset_tp y) (dim_one I) hm)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let f : I ↪ T := ⟨C.E e,fun i k h => ((flag_inj C _ _ _ _).mp h).2⟩
  let F := fun z => mass (raw (record G Z) j (resetK y z) b x)
  have he : ∑ i : I, F (f i) = ∑ z ∈ Finset.univ.map f, F z :=
    (Finset.sum_map _ _ _).symm
  exact he.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => mass_nonneg _))

theorem opened_moment (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) (hm : M*p ≤ dim I) (e : Color) :
    ∑ j, (1 + ((archive G).m j:ℝ)/dim I)^2 *
      mass (opened C (record G Z) e j) ≤ 5 * (N:ℝ) := by
  simp only [mass_opened]
  refine weighted_average _ _ fun i => weighted_average _ _ fun l => ?_
  exact flag_at_cut hG hp hp' hz hm 0 e (C.D e i) (C.F l)

theorem inserted_moment (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) (hm : M*p ≤ dim I) (b e : Color) :
    ∑ j, (1 + ((archive G).m j:ℝ)/dim I)^2 *
      mass (inserted C (record G Z) b e j) ≤ 5 * (N:ℝ) := by
  simp only [mass_inserted]
  refine weighted_average _ _ fun i => ?_
  exact raw_at_cut hG hp hp' hz hm b C.s (C.D e i) C.s

theorem replacement_moment (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) (hm : M*p ≤ dim I) (b : Color) :
    ∑ j, (1 + ((archive G).m j:ℝ)/dim I)^2 *
      mass (replacement C (record G Z) b j) ≤ 5 * (N:ℝ) :=
  raw_at_cut hG hp hp' hz hm b C.s C.s C.s

end QuantumSwitch.Accuracy.Allocation.Factorial
