import Accuracy.Optimal.Moderate.SpreadCost

/-!
# Inserting intermediate row cuts without changing a capped matrix element

Unused lists shrink from the input, used lists shrink from the output.
Thus the same two cutoffs are valid at every depth.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

variable [Fintype G]

structure Truncated (r : Bit → ℕ) (F : Module.End ℂ (Dense k n G)) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  pull : ∀ u, Stable 1 r u →
    ∃ u', Stable 1 r u' ∧ ∀ v, overlap u (F v) = overlap u' v
  send : ∀ v, Stable 0 r v →
    ∃ v', Stable 0 r v' ∧ weight v' ≤ x * weight v ∧
      ∀ u, Stable 1 r u → overlap u (F v) = overlap u v'

variable {F H : Module.End ℂ (Dense k n G)} {x y : ℝ}

theorem Truncated.mul (hF : Truncated r F x) (hH : Truncated r H y) :
    Truncated r (F*H) (x*y) where
  nonneg := mul_nonneg hF.nonneg hH.nonneg
  pull u hu := by
    obtain ⟨u',hu',he⟩ := hF.pull u hu
    obtain ⟨u'',hu'',he'⟩ := hH.pull u' hu'
    exact ⟨u'',hu'',fun v => (he (H v)).trans (he' v)⟩
  send v hv := by
    obtain ⟨v',hv',hw,he⟩ := hH.send v hv
    obtain ⟨v'',hv'',hw',he'⟩ := hF.send v' hv'
    refine ⟨v'',hv'',hw'.trans ?_,?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hw hF.nonneg
    intro u hu
    obtain ⟨u',hu',he''⟩ := hF.pull u hu
    rw [Module.End.mul_apply,he'',he u' hu',← he'',he' u hu]

theorem Truncated.bound (hF : Truncated r F x) (hu : Stable 1 r u) (hv : Stable 0 r v) :
    ‖overlap u (F v)‖^2 ≤ weight u * (x * weight v) := by
  obtain ⟨v',_,hw,he⟩ := hF.send v hv
  rw [he u hu]
  exact (overlap_sq _ _).trans (mul_le_mul_of_nonneg_left hw (weight_nonneg _))

theorem spread_truncated (r : Bit → ℕ) {M : CMatrix (Pair k)} (hx : 0 ≤ x) (hm : Bound x M) :
    Truncated r (spread M : Module.End ℂ (Dense k n G)) x where
  nonneg := hx
  pull u hu := ⟨_,hu.spread Mᴴ,fun v => spread_adjoint M u v⟩
  send v hv := ⟨_,hv.spread M,spread_bound hm v,fun _ _ => rfl⟩

variable [NeZero k]

theorem inked_truncated (D : Letter) (hr : ∀ i, 0 < r i) :
    Truncated r (push (D.inked X Y) : Module.End ℂ (Dense k n G)) (stepCost k r) where
  nonneg := stepCost_nonneg _ _
  pull u hu := by
    refine ⟨∑ t ∈ D.slots X Y, retreat D t u,stable_sum _ (fun t _ => hu.retreat D t),?_⟩
    intro v
    rw [push_inked,overlap_sum_left,overlap_sum_right]
    exact Finset.sum_congr rfl fun t _ => imprint_adjoint D t u v
  send v hv := by
    refine ⟨_,(hv.inked (X := X) (Y := Y) D).screened_other (show (0:Bit) ≠ 1 by decide),
      inked_screened_cost D hr hv,?_⟩
    intro u hu
    rw [(screened_projector _ _).adjoint,hu.screen]

theorem path_truncated (w : List Bool) (hr : ∀ i, 0 < r i) :
    Truncated r (push (printedPath k X Y w) : Module.End ℂ (Dense k n G))
      ((stepCost k r)^(2*w.length+1)) := by
  induction w with
  | nil => simpa only [printedPath,List.length_nil,mul_zero,zero_add,pow_one] using
      (inked_truncated (G := G) (k := k) (X := X) (Y := Y) plusA hr)
  | cons b w ih =>
    have he (M N : PrintBlock k n G) : push (M*N) = push M * push N :=
      LinearMap.ext (push_mul M N)
    rw [printedPath,he,he,List.length_cons,show 2*(w.length+1)+1 = 2*w.length+1+1+1 by omega,
      pow_succ',pow_succ']
    exact (inked_truncated _ hr).mul ((inked_truncated _ hr).mul ih)

theorem travel_truncated (w : List Bool) (hr : ∀ i, 0 < r i)
    {M : CMatrix (Pair k)} (hx : 0 ≤ x) (hm : Bound x M) :
    Truncated r (travel X Y w M : Module.End ℂ (Dense k n G))
      (x * (stepCost k r)^(2*w.length+2)) := by
  rw [pow_succ',← mul_assoc,mul_comm x,travel]
  exact ((inked_truncated plusB hr).mul (spread_truncated r hx hm)).mul (path_truncated w hr)


end QuantumSwitch.Accuracy.Optimal.Moderate
