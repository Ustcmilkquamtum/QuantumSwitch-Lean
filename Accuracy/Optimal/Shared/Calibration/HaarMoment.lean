import Accuracy.Optimal.Shared.Calibration.ArcMoment

/-!
# Even moments between independent Haar endpoints

The diagonalizing frame and the angles are chosen only after fixing
the relative endpoint. No regularity of these choices is used.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

theorem relative_average (g : Pairs T → ℝ) (hg : Continuous g) :
    (∫ p : Pairs T, g p ∂law T) =
      ∫ z : Frame T × Pairs T,
        g (z.2.1, z.2.1 * (z.2.2 * z.1 * z.2.2⁻¹)) ∂unitaryHaarMeasure.prod (law T) := by
  let _ := haar_right_inv (E:=T)
  let G := fun z : Frame T × Pairs T => g (z.2.1, z.2.1 * (z.2.2 * z.1 * z.2.2⁻¹))
  have hc : Continuous G := by unfold G; fun_prop
  have hi : Integrable G (unitaryHaarMeasure.prod (law T)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (p : Pairs T) :
      (∫ D, G (D,p) ∂unitaryHaarMeasure) =
        ∫ W, g (p.1,W) ∂unitaryHaarMeasure := by
    have he' (D : Frame T) :
        G (D,p) = g (p.1,(p.1*p.2) * (D * p.2⁻¹)) := by
      simp only [G,mul_assoc]
    simp_rw [he']
    rw [integral_mul_right_eq_self (μ:=unitaryHaarMeasure)
      (fun D => g (p.1,(p.1*p.2) * D)) _,integral_mul_left_eq_self
        (μ:=unitaryHaarMeasure) (fun D => g (p.1,D)) _]
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  rw [integral_prod _ (show Integrable g (law T) from
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h := hi.integral_prod_right
  simp_rw [he] at h
  rw [integral_prod _ h]
  simp

theorem relative_moment {f : CMatrix T → ℝ} {B : ℝ} {m : ℕ}
    (hf : ContDiff ℝ 1 f) (hb : 0 ≤ B)
    (hl : ∀ (V : Frame T) A, |fderiv ℝ f V.val A| ≤ B * hs A)
    (hm : 0 < m) (D : Frame T) :
    (∫ p : Pairs T, |f (p.1 * (p.2 * D * p.2⁻¹)).val - f p.1.val|^(2*m) ∂law T) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  obtain ⟨V,φ,hp,hq,he⟩ := balanced_unitary D
  have hd : D = arc φ V 1 := Subtype.ext (he.trans (arc_one φ V).symm)
  let _ := haar_right_inv (E:=T)
  have h := integral_mul_right_eq_self (μ:=law T)
    (fun p : Pairs T => |f (p.1 * arc φ p.2 1).val - f p.1.val|^(2*m)) (1,V)
  simp only [Prod.fst_mul,Prod.snd_mul,mul_one,arc_shift,← hd] at h
  exact h.trans_le (fixed_path_moment hf hb hl φ hp hq hm)

theorem haar_moment {f : CMatrix T → ℝ} {B : ℝ} {m : ℕ}
    (hf : ContDiff ℝ 1 f) (hb : 0 ≤ B)
    (hl : ∀ (V : Frame T) A, |fderiv ℝ f V.val A| ≤ B * hs A) (hm : 0 < m) :
    (∫ p : Pairs T, |f p.2.val - f p.1.val|^(2*m) ∂law T) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  have hc := hf.continuous
  rw [relative_average _ (by fun_prop)]
  refine product_average ?_ (fun U => relative_moment hf hb hl hm U)
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
