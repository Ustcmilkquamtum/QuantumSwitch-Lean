import Accuracy.Score.Polar.Stationary
import Accuracy.Score.Wirtinger.Branch
import Accuracy.Score.Loss

/-!
# Pointwise low-spectrum condition in the erasure polynomial bound

Projecting coefficients changes neither the physical marginal on the
admissible interval nor its integrated score. No independence of the
monomials is assumed.
-/

open Matrix QIT MeasureTheory MeasureTheory.Measure QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {K L : CMatrix I} {p : ℝ}

theorem physical_coordinate (hp : 0 < p) (hh : ‖H p K‖ ≤ 7/16) :
    ∃ x : Raw I, ‖scaled x‖ ≤ 1/2 ∧ Wirtinger.gram K = success p x := by
  let Y := (H p K).val
  let x := Wirtinger.flat ((σ I : ℂ)⁻¹ • Y)
  have hx : scaled x = Y := by
    rw [scaled,show Gaussian.array x = (σ I : ℂ)⁻¹ • Y from rfl,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (σ_pos I).ne')]
  refine ⟨x,?_,?_⟩
  · rw [hx]
    exact le_trans hh (by norm_num)
  have hy : Yᴴ = Y := (H p K).property
  rw [success, erasure_real, hx,hy,smul_add,smul_smul, ← two_smul ℝ,smul_smul,
    show p / 2 * 2 = p by ring,show p / 2 * 3 = 3*p/2 by ring]
  change Wirtinger.gram K = 1 - ((3 * p / 2) • (1 : CMatrix I) +
    p • p⁻¹ • (1 - Wirtinger.gram K - (3 * p / 2) • (1 : CMatrix I)))
  rw [smul_inv_smul₀ hp.ne']
  abel

variable {m q ℓ : ℕ} {α : ℝ} {F : Branch I m q}

def physicalMass (F : Branch I m q) (K : CMatrix I) : ℝ :=
  mass (recordVector F K (CFC.sqrt (1 - Wirtinger.gram K)))

omit [Nonempty I] in
theorem mass_trace (F : Branch I m q) (ht : Test p K L) :
    physicalMass F K = (Wirtinger.raw F K).trace.re := by
  have he : Lᴴ * L = 1 - Wirtinger.gram K := by rw [Wirtinger.gram,ht.complete,sub_sub_cancel]
  have hs : CFC.sqrt (1 - Wirtinger.gram K) = L := by
    rw [← he]
    exact CFC.sqrt_unique (by rw [ht.hermitian]) ht.positive
  rw [physicalMass,hs,Wirtinger.raw_marginal F K L he,marginal,partialTraceB_trace]
  rfl

omit [Nonempty I] in
theorem same_records (F : Branch I m q) (α : ℝ)
    (he : low α (Γ I m) * (F * monomial q K) = F * monomial q K) :
    recordVector (low α (Γ I m) * F) K L = recordVector F K L := by
  simp only [recordVector,Matrix.mul_assoc,he]

theorem orbit_trace (F : Branch I m q) (ht : Test p K L) :
    (∫ U : Rotation I, (Wirtinger.raw F (Wirtinger.act U K)).trace ∂unitaryHaarMeasure) =
      (Wirtinger.F F (Wirtinger.gram K)).trace := by
  have he : Lᴴ * L = 1 - Wirtinger.gram K := by rw [Wirtinger.gram,ht.complete,sub_sub_cancel]
  have hh (U : Rotation I) : Wirtinger.raw F (Wirtinger.act U K) = marginal F (U.valᵀ * K) L :=
    Wirtinger.raw_marginal F _ _ (by rw [Wirtinger.gram_act]; exact he)
  simp_rw [hh, Wirtinger.physical_F F K L he]
  exact ((Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap.integral_comp_comm
    (marginal_integrable F K L))

theorem orbit_low (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hF : low α (Γ I m) * F = F) (hℓ : q ≤ ℓ) (hh : ‖H p K‖ ≤ 7/16) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) *
      (∫ U : Rotation I, (Wirtinger.raw F (Wirtinger.act U K)).trace ∂unitaryHaarMeasure).re ≤
      (∫ U : Rotation I, Wirtinger.J (Wirtinger.raw F) (Wirtinger.act U K)
        ∂unitaryHaarMeasure).re := by
  obtain ⟨x,hx,hg⟩ := physical_coordinate hp hh
  obtain ⟨hk,_,_,ht⟩ := H_interval hp hq hh
  have he := Wirtinger.physical_low hF ha hp hq hℓ hx hg hk
  rw [Wirtinger.raw_J _ hk] at he
  rw [orbit_trace F ht]
  exact he

variable (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν]
    {g : Herm I → ℝ} {t : ℝ} [IsProbabilityMeasure (law ν p t g)]

omit [IsAddHaarMeasure ν] in
theorem trace_integrable (F : Branch I m q) (hp : 0 < p) (hq : p ≤ 1/4)
    (hg : Continuous g) (hw : InWindow g) :
    Integrable (fun K => (Wirtinger.raw F K).trace) (law ν p t g) := by
  have h : Continuous (fun K => (Wirtinger.raw F K).trace) :=
    (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap.continuous.comp
      (Wirtinger.raw_smooth F).continuous
  have hs : IsCompact (tsupport (flatDensity p t g)) := flat_compact hp hq _ hw
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn h.continuousOn
  exact (integrable_const B).mono' h.aestronglyMeasurable ((law_support ν p t hg).mono hB)

omit [IsAddHaarMeasure ν] [IsProbabilityMeasure (law ν p t g)] in
theorem mass_ae (F : Branch I m q) (hp : 0 < p) (hq : p ≤ 1/4)
    (hg : Continuous g) (hw : InWindow g) :
    physicalMass F =ᵐ[law ν p t g] (fun K => (Wirtinger.raw F K).trace.re) := by
  filter_upwards [law_support ν p t hg] with K hK
  obtain ⟨_,_,L,hL⟩ := H_interval hp hq (confined hw hK)
  exact mass_trace F hL

theorem coefficient_low (hp : 0 < p) (hq : p ≤ 1/4) (hg : Continuous g) (hw : InWindow g)
    (ha : 0 ≤ α) (hF : low α (Γ I m) * F = F) (hℓ : q ≤ ℓ)
    (hi : Integrable (Wirtinger.J (Wirtinger.raw F)) (law ν p t g)) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * (∫ K, physicalMass F K ∂law ν p t g) ≤
      (∫ K, Wirtinger.J (Wirtinger.raw F) K ∂law ν p t g).re := by
  have hm := trace_integrable (t := t) ν F hp hq hg hw
  obtain ⟨hm',hm''⟩ := orbit_identity ν hg hm
  obtain ⟨hi',hi''⟩ := orbit_identity ν hg hi
  rw [integral_congr_ae (mass_ae (t := t) ν F hp hq hg hw)]
  change _ * (∫ K, RCLike.re (Wirtinger.raw F K).trace ∂law ν p t g) ≤
    RCLike.re (∫ K, Wirtinger.J (Wirtinger.raw F) K ∂law ν p t g)
  rw [integral_re hm,hm'',hi'']
  refine le_trans (le_of_eq (congrArg (fun x => -(2 * ℓ / (Fintype.card I:ℝ)^2 + α / p) * x)
    (integral_re hm').symm)) ?_
  refine le_trans ?_ (integral_re hi').le
  rw [← integral_const_mul]
  refine integral_mono_ae (hm'.re.const_mul _) hi'.re ?_
  filter_upwards [law_support ν p t hg] with K hK
  exact orbit_low ha hp hq hF hℓ (confined hw hK)

/-- The hypothesis concerns the raw polynomial evaluated at each admissible K.
The right hand integral is the derivative of its full physical marginal. -/
theorem scorelow (hp : 0 < p) (hq : p ≤ 1/4) (ht : 0 < t)
    (hg : ContDiff ℝ ∞ g) (hw : InWindow g) (hn : ∀ Y, 0 ≤ g Y)
    (ha : 0 ≤ α) (hℓ : q ≤ ℓ)
    (hF : ∀ K L : CMatrix I, Test p K L → low α (Γ I m) * (F * monomial q K) = F * monomial q K) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * (∫ K, physicalMass F K ∂law ν p t g) ≤
      (∫ K, Wirtinger.J (Wirtinger.raw F) K ∂law ν p t g).re := by
  let G := low α (Γ I m) * F
  have hG : low α (Γ I m) * G = G := by unfold G; rw [← Matrix.mul_assoc,low_square]
  have hr : Wirtinger.raw G =ᵐ[law ν p t g] Wirtinger.raw F := by
    filter_upwards [law_support ν p t hg.continuous] with K hK
    obtain ⟨_,_,L,hL⟩ := H_interval hp hq (confined hw hK)
    have he : Lᴴ * L = 1 - Wirtinger.gram K := by rw [Wirtinger.gram,hL.complete,sub_sub_cancel]
    rw [Wirtinger.raw_marginal G K L he,Wirtinger.raw_marginal F K L he]
    simp only [marginal,recordState,G,same_records F α (hF K L hL)]
  have hm : physicalMass G =ᵐ[law ν p t g] physicalMass F :=
    (mass_ae (t := t) ν G hp hq hg.continuous hw).trans
      ((hr.fun_comp fun M => M.trace.re).trans
        (mass_ae (t := t) ν F hp hq hg.continuous hw).symm)
  have h₁ := physical_parts ν hp hq ht hg hw hn (Wirtinger.raw_smooth G)
  have h₂ := physical_parts ν hp hq ht hg hw hn (Wirtinger.raw_smooth F)
  have he : (∫ K, Wirtinger.J (Wirtinger.raw G) K ∂law ν p t g) =
      ∫ K, Wirtinger.J (Wirtinger.raw F) K ∂law ν p t g := by
    rw [h₁.eq,h₂.eq]
    apply integral_congr_ae
    filter_upwards [hr] with K hK
    rw [hK]
  rw [← he, ← integral_congr_ae hm]
  exact coefficient_low ν hp hq hg.continuous hw ha hG hℓ h₁.left

end QuantumSwitch.Accuracy.Score.Polar
