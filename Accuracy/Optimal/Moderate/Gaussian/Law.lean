import Accuracy.Optimal.Moderate.Gaussian.Slope
import Accuracy.Optimal.Moderate.Gaussian.Plateau

/-! # Existence of the product law with the prescribed physical support -/

open Matrix QIT MeasureTheory Metric
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ} [NeZero k]

theorem entry_size (x : Draw k) (j : Fin 3) :
    ‖entry x j‖ = scale k * ‖array (draw x j)‖ := by
  rw [entry_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos k)]

theorem raw_to_good (x : Draw k) (h : ∀ j, ‖array (draw x j)‖ ≤ 32 * Real.sqrt k) :
    Good x := by
  intro j
  rw [entry_size,scale,C,inv_mul_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))),mul_comm]
  exact h j

theorem Cut.product_support (p : Cut k) (x : Draw k) (hx : x ∈ tsupport p.product) :
    Good x := by
  apply raw_to_good
  intro j
  have he : tsupport p.product ⊆
      {y | ‖array (draw y j)‖ ≤ 32 * Real.sqrt k} := by
    refine closure_minimal ?_ (isClosed_le (array_draw j).norm continuous_const)
    intro y hy
    refine p.support _ (subset_tsupport _ ?_)
    exact (Finset.prod_ne_zero_iff.mp hy) j (Finset.mem_univ j)
  exact he hx

theorem Cut.product_compact (p : Cut k) : HasCompactSupport p.product := by
  have ht : 0 < scale k := scale_pos k
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Draw k) (C / scale k))
  intro x hx
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    (div_nonneg (zero_le_one.trans C_ge) ht.le)]
  rintro ⟨j,m⟩
  have he := (p.product_support x (subset_tsupport _ hx)).coord_le j m
  rw [le_div_iff₀ ht,mul_comm]
  rw [coord,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at he
  exact he

theorem exists_law (k : ℕ) [NeZero k] (hk : 200 ≤ k) : Nonempty (Law k) := by
  obtain ⟨p⟩ := cut_exists k
  refine ⟨⟨p.product,p.product_regular,p.product_compact,p.product_bounds,
    p.product_support,p.product_plateau,?_,p.product_slope⟩⟩
  have hi := p.product_regular.continuous.integrable_of_hasCompactSupport
    (μ:=standard (Axis k)) p.product_compact
  simpa only [mul_one] using plateau_lower hk hi zero_le_one (fun x => (p.product_bounds x).1)
    (fun x hx => (p.product_plateau _ (core_inside hx.1)).ge)

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
