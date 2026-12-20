import QuantumSwitch.Haar.Total
import QIT.States.Purification.GramFactorization

/-!
# Realizing an isometry and rotating its input basis

The Gram factorization also applies to singular matrices. No full-rank
hypothesis or measurable choice of extensions is needed.
-/

open QIT Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]

theorem same_gram {X Y : Matrix E K ℂ} (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U : Frame E, Y = U.val * X := by
  have he : Xᵀ * Xᵀᴴ = Yᵀ * Yᵀᴴ := by
    simpa only [transpose_mul,transpose_conjTranspose,conjTranspose_transpose] using congrArg Matrix.transpose h
  obtain ⟨V,hv⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    Xᵀ Yᵀ he le_rfl
  refine ⟨⟨V.matrix,Matrix.mem_unitaryGroup_iff'.mpr V.isometry⟩,?_⟩
  simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose hv

variable (ι : K ↪ E)

omit [Fintype K] [DecidableEq K] in
theorem cols_mul (U V : Frame E) : cols ι (U*V) = U.val * cols ι V := by
  ext a i
  change (U.val * V.val) a (ι i) = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rfl

omit [Fintype K] [DecidableEq K] in
theorem base_cols (U : Frame E) : U.val * cols ι 1 = cols ι U := by
  rw [← cols_mul,mul_one]

theorem isometry_cols (X : Matrix E K ℂ) (h : Xᴴ * X = 1) : ∃ U, X = cols ι U := by
  obtain ⟨U,he⟩ := same_gram ((cols_iso ι 1).trans h.symm)
  exact ⟨U,he.trans (base_cols _ _)⟩

theorem right_extension (U : Frame K) :
    ∃ V : Frame E, ∀ W : Frame E, cols ι (W*V) = cols ι W * U.val := by
  have h : (cols ι 1 * U.val)ᴴ * (cols ι 1 * U.val) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (cols ι 1)ᴴ,cols_iso,one_mul]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property
  obtain ⟨V,hv⟩ := isometry_cols ι _ h
  refine ⟨V,fun W => ?_⟩
  rw [cols_mul,← hv,← Matrix.mul_assoc,base_cols]

omit [Fintype K] [DecidableEq K] in
@[fun_prop] theorem continuous_cols : Continuous (cols ι) :=
  continuous_matrix fun a i => continuous_subtype_val.matrix_elem a (ι i)

variable [Nonempty E]

theorem haar_right_inv : Measure.IsMulRightInvariant (unitaryHaarMeasure (a := E)) := by
  have h : Measure.IsHaarMeasure (unitaryHaarMeasure (a := E)) := by
    unfold unitaryHaarMeasure
    infer_instance
  exact ⟨fun _ => Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem rotate_columns (f : Matrix E K ℂ → Matrix E K ℂ → ℝ) (U : Pairs K) :
    (∫ X : Pairs E, f (cols ι X.1 * U.1.val) (cols ι X.2 * U.2.val) ∂law E) =
      ∫ X : Pairs E, f (cols ι X.1) (cols ι X.2) ∂law E := by
  obtain ⟨V,hv⟩ := right_extension ι U.1
  obtain ⟨W,hw⟩ := right_extension ι U.2
  let _ := haar_right_inv (E := E)
  have h := integral_mul_right_eq_self (μ := law E)
    (fun X : Pairs E => f (cols ι X.1) (cols ι X.2)) (V,W)
  simpa only [Prod.fst_mul,Prod.snd_mul,hv,hw] using h

variable [Nonempty K]

theorem jointly_integrable (f : Matrix E K ℂ → Matrix E K ℂ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    Integrable (fun Z : Pairs E × Pairs K =>
      f (cols ι Z.1.1 * Z.2.1.val) (cols ι Z.1.2 * Z.2.2.val)) ((law E).prod (law K)) := by
  have hc : Continuous (fun Z : Pairs E × Pairs K =>
      f (cols ι Z.1.1 * Z.2.1.val) (cols ι Z.1.2 * Z.2.2.val)) :=
    hf.comp (Continuous.prodMk
      (((continuous_cols ι).comp (continuous_fst.comp continuous_fst)).matrix_mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
      (((continuous_cols ι).comp (continuous_snd.comp continuous_fst)).matrix_mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype E] [DecidableEq E] [Nonempty E] in
theorem orbit_integrable (f : Matrix E K ℂ → Matrix E K ℂ → ℝ)
    (hf : Continuous (Function.uncurry f)) (W V : Matrix E K ℂ) :
    Integrable (fun U : Pairs K => f (W * U.1.val) (V * U.2.val)) (law K) :=
  pair_integrable (hf.comp (Continuous.prodMk
    (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_fst))
    (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_snd))))

theorem average_columns (f : Matrix E K ℂ → Matrix E K ℂ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ X : Pairs E, ∫ U : Pairs K,
      f (cols ι X.1 * U.1.val) (cols ι X.2 * U.2.val) ∂law K ∂law E) =
      ∫ X : Pairs E, f (cols ι X.1) (cols ι X.2) ∂law E := by
  rw [integral_integral_swap (jointly_integrable ι f hf)]
  simp_rw [rotate_columns ι f]
  simp

omit [Fintype K] [DecidableEq K] [Nonempty K] in
theorem columns_integrable (f : Matrix E K ℂ → Matrix E K ℂ → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    Integrable (fun X : Pairs E => f (cols ι X.1) (cols ι X.2)) (law E) :=
  pair_integrable (hf.comp (((continuous_cols ι).comp continuous_fst).prodMk
    ((continuous_cols ι).comp continuous_snd)))

theorem orbit_dominate (f g : Matrix E K ℂ → Matrix E K ℂ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) (B : ℝ)
    (h : ∀ X : Pairs E, (∫ U : Pairs K,
        f (cols ι X.1 * U.1.val) (cols ι X.2 * U.2.val) ∂law K) ≤
        g (cols ι X.1) (cols ι X.2) * B) :
    (∫ X : Pairs E, f (cols ι X.1) (cols ι X.2) ∂law E) ≤
      (∫ X : Pairs E, g (cols ι X.1) (cols ι X.2) ∂law E) * B := by
  rw [← average_columns ι f hf,← integral_mul_const]
  exact integral_mono (jointly_integrable ι f hf).integral_prod_left
    ((columns_integrable ι g hg).mul_const B) h

end QuantumSwitch.Haar
