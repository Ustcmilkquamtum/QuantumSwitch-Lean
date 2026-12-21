import Accuracy.Optimal.Moderate.Gaussian.Single

/-! # A derivative bound for the product of the three smooth cutoffs -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator NNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Cut
open Lower Lower.Frame Gaussian

variable {k : ℕ} (p : Cut k)

def product (x : Draw k) := ∏ j, p.f (draw x j)

theorem factor_regular (j : Fin 3) : ContDiff ℝ 1 (fun x : Draw k => p.f (draw x j)) := by
  exact p.regular.comp (contDiff_pi.mpr fun _ => by unfold draw; fun_prop)

theorem product_regular : ContDiff ℝ 1 p.product :=
  contDiff_prod fun _ _ => p.factor_regular _

theorem product_bounds (x : Draw k) : p.product x ∈ Set.Icc 0 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (p.bounds _).1),
    Finset.prod_le_one₀ (fun _ _ => (p.bounds _).1) (fun _ _ => (p.bounds _).2)⟩

theorem product_plateau (x : Draw k) (hx : x ∈ inside k) : p.product x = 1 :=
  Finset.prod_eq_one fun j _ => p.plateau _ (hx j)

theorem factor_lipschitz (j : Fin 3) :
    LipschitzWith (k:ℝ≥0) (fun x : Draw k => (p.f (draw x j):ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Complex.isometry_ofReal.dist_eq]
  refine (p.lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm (x-y) (j,i)

theorem factor_slope (j : Fin 3) (i : Axis k) (x : Draw k) :
    ‖wir i (fun y => (p.f (draw y j):ℂ)) x‖ ≤ (k:ℝ) := by
  let F := fun y : Draw k => (p.f (draw y j):ℂ)
  have hd (z : ℂ) (hz : ‖z‖ = 1) :
      ‖fderiv ℝ F x (Pi.single i z)‖ ≤ (k:ℝ) := by
    simpa only [Pi.norm_single,hz,mul_one,NNReal.coe_natCast] using
      (fderiv ℝ F x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ
        (p.factor_lipschitz j)) (Pi.single i z)
  rw [wir,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (hd 1 norm_one) (hd _ Complex.norm_I)).trans_eq (by ring)

theorem product_slope (i : Axis k) (x : Draw k) :
    ‖wir i (fun y => (p.product y:ℂ)) x‖ ≤ 3 * k := by
  have hf (j : Fin 3) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y : Draw k => (p.f (draw y j):ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp (p.factor_regular j)).differentiable (by simp) x
  simp only [product,Complex.ofReal_prod,wir_prod i _ hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (k:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,norm_prod]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (p.factor_slope j i x)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.bounds _).1]
        exact (p.bounds _).2
    _ = _ := by simp

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Cut
