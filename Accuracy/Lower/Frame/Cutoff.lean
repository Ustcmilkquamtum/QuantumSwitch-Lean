import Accuracy.Lower.Frame.Margin
import Accuracy.Lower.Frame.Mollify
import QuantumSwitch.Gaussian.Wirtinger

/-!
# The cutoff in the circular Gaussian coordinates

Mollification is performed in the Euclidean norm. Pulling back to the
product space keeps the derivative estimate in the coordinate directions
used for integration by parts.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory Metric Gaussian
open scoped ComplexConjugate Matrix.Norms.L2Operator NNReal

variable {h k : ℕ} {I : Type} [Fintype I]

structure Cutoff (h k : ℕ) where
  w : Sample h k → ℝ
  regular : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  support : tsupport w ⊆ Region h k
  bounds : ∀ x, w x ∈ Set.Icc 0 1
  mass : 1/2 ≤ ∫ x, w x ∂standard (Active h k)
  slope : ∀ i x, ‖wir i (fun y => (w y : ℂ)) x‖ ≤ 16 / (k:ℝ)

private theorem compact_region {w : Sample h k → ℝ} (hs : tsupport w ⊆ Region h k) :
    HasCompactSupport w := by
  let L : CMatrix (Rect h k) →ₗ[ℂ] Sample h k :=
    { toFun := fun M p => M (p.1.1,p.2.1) (p.1.2,p.2.2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : CMatrix (Rect h k)) (32*k)).image L.continuous_of_finiteDimensional)
  intro x hx
  exact ⟨shell x,mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (hs (subset_tsupport _ hx)).1),rfl⟩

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

theorem exists_cutoff (h k : ℕ) [NeZero k] (hk : 200 ≤ k) (hh : 100*h ≤ k) :
    Nonempty (Cutoff h k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hm := good_tail h k hk hh
  have hn : (Good h k).Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs,Set.compl_empty,probReal_univ] at hm
    norm_num at hm
  obtain ⟨F,hc,hl,hb,he,hs⟩ := smooth_cutoff (euclid '' Good h k)
    (by positivity : 0 < (k:ℝ)/16)
  let w := F ∘ euclid (I := Active h k)
  have hreg : ContDiff ℝ 1 w := hc.comp euclid_regular
  have hsupp : tsupport w ⊆ Region h k := by
    intro x hx
    have hr : infDist (euclid x) (euclid '' Good h k) ≤ 3*((k:ℝ)/16) :=
      hs (tsupport_comp_subset_preimage F euclid_regular.continuous hx)
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := (infDist_lt_iff (hn.image euclid)).mp
      (hr.trans_lt (by linarith only [hk'] : 3*((k:ℝ)/16) < (k:ℝ)/4))
    exact good_neighborhood hy hd.le
  have hcomp := compact_region hsupp
  refine ⟨w,hreg,hcomp,hsupp,fun x => hb (euclid x),?_,?_⟩
  · exact mass_plateau hm (hreg.continuous.integrable_of_hasCompactSupport hcomp)
      hreg.continuous.measurable (fun x => (hb _).1)
      (fun _ hx => he _ (Set.mem_image_of_mem euclid hx))
  · intro i x
    refine (euclid_slope hc hl i x).trans (le_of_eq ?_)
    change ((k:ℝ)/16)⁻¹ = 16 / (k:ℝ)
    rw [inv_div]

end QuantumSwitch.Accuracy.Lower.Frame
