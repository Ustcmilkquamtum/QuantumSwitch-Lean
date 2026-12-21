import Accuracy.Optimal.Shared.Calibration.Tuple
import Accuracy.Lower.Frame.Mollify

/-! # Product Hilbert--Schmidt coordinates for smooth separation of sets -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator NNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Haar

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def point (p : Orient T n) : Vec (Fin n × T × T) :=
  WithLp.toLp 2 fun x => entries (p x.1).val x.2

@[fun_prop] theorem point_continuous : Continuous (point (T:=T) (n:=n)) := by
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi fun x => (continuous_apply x.2).comp
    (entries_continuous.comp (continuous_subtype_val.comp (continuous_apply x.1)))

def gap (p q : Orient T n) : ℝ := dist (point p) (point q)

@[fun_prop] theorem gap_continuous :
    Continuous (fun z : Orient T n × Orient T n => gap z.1 z.2) :=
  (point_continuous.comp continuous_fst).dist (point_continuous.comp continuous_snd)

theorem gap_sq (p q : Orient T n) :
    gap p q ^ 2 = ∑ j, hs ((p j).val - (q j).val)^2 := by
  simp_rw [hs_sq]
  rw [gap,dist_eq_norm]
  change ‖WithLp.toLp 2 (fun x : Fin n × T × T =>
    entries (p x.1).val x.2 - entries (q x.1).val x.2)‖^2 = _
  rw [← lengthSq_norm,lengthSq_sum]
  rfl

theorem gap_component (p q : Orient T n) (i : Fin n) :
    hs ((p i).val - (q i).val) ≤ gap p q := by
  rw [← sq_le_sq₀ (hs_nonneg _) (show 0 ≤ gap p q from dist_nonneg),gap_sq]
  exact Finset.single_le_sum (f:=fun j => hs ((p j).val - (q j).val)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def feed (i : Fin n) : CMatrix T →ₗ[ℝ] Vec (Fin n × T × T) where
  toFun A := WithLp.toLp 2 fun x => if x.1 = i then entries A x.2 else 0
  map_add' A B := by ext x; by_cases h : x.1 = i <;> simp [h,entries]
  map_smul' c A := by ext x; by_cases h : x.1 = i <;> simp [h,entries]

omit [DecidableEq T] in
theorem feed_norm (i : Fin n) (A : CMatrix T) : ‖feed i A‖ = hs A := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (hs_nonneg _),hs_sq]
  change ‖WithLp.toLp 2 (fun x : Fin n × T × T =>
    if x.1 = i then entries A x.2 else 0)‖^2 = _
  rw [← lengthSq_norm,lengthSq_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj,lengthSq]

theorem point_update (p : Orient T n) (i : Fin n) (W : Frame T) :
    point (Function.update p i W) =
      feed i W.val + (point p - feed i (p i).val) := by
  ext ⟨j,x⟩
  by_cases h : j = i <;> simp [h,point,feed]

theorem selective_of_smooth {F : Vec (Fin n × T × T) → ℝ}
    {b : ℝ≥0} (hc : ContDiff ℝ 1 F) (hl : LipschitzWith b F) :
    Selective (fun p => F (point p)) b := by
  refine ⟨hc.continuous.comp point_continuous,fun p i => ?_⟩
  let L := (feed (T:=T) i).toContinuousLinearMap
  let d := point p - feed i (p i).val
  let g := fun X => L X + d
  have hg : ContDiff ℝ 1 g := L.contDiff.add contDiff_const
  refine ⟨F ∘ g,hc.comp hg,fun W A => ?_,fun W => ?_⟩
  · have he := ((hc.differentiable (by simp) (g W.val)).hasFDerivAt.comp W.val
      (L.hasFDerivAt.add_const d)).fderiv
    change fderiv ℝ (F ∘ g) W.val = (fderiv ℝ F (g W.val)).comp L at he
    rw [he,ContinuousLinearMap.comp_apply,← Real.norm_eq_abs]
    exact ((fderiv ℝ F _).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hl) _).trans_eq
      (congrArg ((b:ℝ) * ·) (feed_norm i A))
  · change F (g W.val) = F (point (Function.update p i W))
    rw [point_update]
    rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
