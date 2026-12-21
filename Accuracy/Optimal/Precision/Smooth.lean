import Accuracy.Optimal.Precision.Sheets

/-!
# Truncating the physical Gaussian measure

We use the same real Euclidean mollifier and the same conversion to a
coordinate Wirtinger bound as in Accuracy.Lower.Frame.Cutoff, with a
simultaneous support condition for the full set of rotated metrics.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory Metric
open scoped NNReal

namespace Prior
variable {I : Type} [Fintype I]

structure Window (O : Angles k K) where
  w : Point k → ℝ
  regular : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  support : tsupport w ⊆ region O (32*k)
  bounds : ∀ x, w x ∈ Set.Icc 0 1
  mass : 1/2 ≤ ∫ x, w x ∂standard (Ix k)
  slope : ∀ i x, ‖wir i (fun y => (w y : ℂ)) x‖ ≤ 16 / (k:ℝ)

private theorem bounded_support {O : Angles k K} {w : Point k → ℝ}
    (hs : tsupport w ⊆ region O (32*k)) : HasCompactSupport w := by
  let L : CMatrix (Pair k) →ₗ[ℂ] Point k :=
    { toFun := vector
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : CMatrix (Pair k)) (32*k)).image L.continuous_of_finiteDimensional)
  intro x hx
  exact ⟨Gaussian.array x,mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact hs (subset_tsupport _ hx) none),rfl⟩

private theorem mass_plateau {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} {w : Ω → ℝ}
    (hm : μ.real Sᶜ ≤ 1/2) (hw : Integrable w μ) (hc : Measurable w)
    (hn : ∀ x, 0 ≤ w x) (he : ∀ x ∈ S, w x = 1) :
    1/2 ≤ ∫ x, w x ∂μ := by
  let T := {x | w x = 1}
  have ht : MeasurableSet T := measurableSet_eq_fun hc measurable_const
  have hu := (measureReal_mono (show Tᶜ ⊆ Sᶜ from
    Set.compl_subset_compl.mpr (fun x hx => he x hx)) (measure_ne_top μ _)).trans hm
  rw [probReal_compl_eq_one_sub ht] at hu
  refine le_trans ?_ (integral_mono ((integrable_const (1:ℝ)).indicator ht) hw ?_)
  · rw [integral_indicator_const 1 ht,smul_eq_mul,mul_one]
    linarith
  · intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx,show w x = 1 from hx]
    · rw [Set.indicator_of_notMem hx]
      exact hn x

private theorem euclid_regular : ContDiff ℝ 1 (euclid (I := I)) :=
  ((EuclideanSpace.equiv I ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff

private theorem euclid_slope [DecidableEq I] {F : EuclideanSpace ℂ I → ℝ}
    {b : ℝ≥0} (hc : ContDiff ℝ 1 F) (hl : LipschitzWith b F) (i : I) (x : I → ℂ) :
    ‖wir i (fun y => (F (euclid y) : ℂ)) x‖ ≤ b := by
  let L := (EuclideanSpace.equiv I ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  let G := Complex.ofRealCLM ∘ F ∘ L
  have he := (Complex.ofRealCLM.hasFDerivAt (x := F (L x))).comp x
    (((hc.differentiable (by simp) (L x)).hasFDerivAt).comp x L.hasFDerivAt)
  have hd (z : ℂ) (hz : ‖z‖ = 1) : ‖fderiv ℝ G x (Pi.single i z)‖ ≤ (b : ℝ) := by
    have hn : ‖L (Pi.single i z)‖ = 1 := by
      change ‖(EuclideanSpace.equiv I ℂ).symm (Pi.single i z)‖ = 1
      have hw : weight (Pi.single i z) = 1 := by
        rw [weight,Finset.sum_eq_single i]
        · simp [hz]
        · exact fun j _ h => by simp [h]
        · simp
      rw [← weight_l2] at hw
      nlinarith only [hw,norm_nonneg ((EuclideanSpace.equiv I ℂ).symm (Pi.single i z))]
    unfold G
    rw [he.fderiv]
    change ‖((fderiv ℝ F (L x) (L (Pi.single i z))) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    simpa only [hn,mul_one] using (fderiv ℝ F (L x)).le_of_opNorm_le
      (norm_fderiv_le_of_lipschitz ℝ hl) (L (Pi.single i z))
  change ‖wir i G x‖ ≤ _
  rw [wir,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith only [hd 1 norm_one,hd _ Complex.norm_I]


theorem window [NeZero k] (O : Angles k K) (hk : Fintype.card (Index K) ≤ k) :
    Nonempty (Window O) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hm := good O hk
  have hn : (region O (16*k)).Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs,Set.compl_empty,probReal_univ] at hm
    norm_num at hm
  obtain ⟨F,hc,hl,hb,he,hs⟩ := smooth_cutoff (euclid '' region O (16*k))
    (by positivity : 0 < (k:ℝ)/16)
  let w := F ∘ euclid (I := Ix k)
  have hreg : ContDiff ℝ 1 w := hc.comp euclid_regular
  have hsupp : tsupport w ⊆ region O (32*k) := by
    intro x hx
    have hr : infDist (euclid x) (euclid '' region O (16*k)) ≤ 3*((k:ℝ)/16) :=
      hs (tsupport_comp_subset_preimage F euclid_regular.continuous hx)
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := (infDist_lt_iff (hn.image euclid)).mp
      (hr.trans_lt (by linarith only [hk'] : 3*((k:ℝ)/16) < (k:ℝ)/4))
    exact grow O hy hd.le
  have hcomp := bounded_support hsupp
  refine ⟨w,hreg,hcomp,hsupp,fun x => hb (euclid x),?_,?_⟩
  · exact mass_plateau hm (hreg.continuous.integrable_of_hasCompactSupport hcomp)
      hreg.continuous.measurable (fun x => (hb _).1)
      (fun _ hx => he _ (Set.mem_image_of_mem euclid hx))
  · intro i x
    refine (euclid_slope hc hl i x).trans (le_of_eq ?_)
    change ((k:ℝ)/16)⁻¹ = 16 / (k:ℝ)
    rw [inv_div]

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
