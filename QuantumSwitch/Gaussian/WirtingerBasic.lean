import QuantumSwitch.Gaussian.Density

/-!
# Wirtinger derivatives in finite complex coordinate spaces

The derivatives are defined using real Fréchet derivatives. In particular
the formulas apply to non-holomorphic products of entries and their
complex conjugates.
-/

noncomputable section
namespace QuantumSwitch.Gaussian

open scoped ComplexConjugate
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℂ}
  {f g : (I → ℂ) → ℂ}

def wir (i : I) (f : (I → ℂ) → ℂ) (x : I → ℂ) : ℂ :=
  (fderiv ℝ f x (Pi.single i 1) - Complex.I * fderiv ℝ f x (Pi.single i Complex.I)) / 2

omit [Fintype I] in
theorem wir_congr (i : I) (h : f =ᶠ[nhds x] g) : wir i f x = wir i g x := by
  rw [wir,wir,h.fderiv_eq]

omit [Fintype I] in
@[simp] theorem wir_const (i : I) (z : ℂ) (x : I → ℂ) : wir i (fun _ => z) x = 0 := by
  simp [wir]

theorem wir_add (i : I) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    wir i (fun y => f y + g y) x = wir i f x + wir i g x := by
  simp only [wir,fderiv_fun_add hf hg,_root_.add_apply]
  ring

theorem wir_sub (i : I) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    wir i (fun y => f y - g y) x = wir i f x - wir i g x := by
  simp only [wir,fderiv_fun_sub hf hg,_root_.sub_apply]
  ring

theorem wir_mul (i : I) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    wir i (fun y => f y * g y) x = wir i f x * g x + f x * wir i g x := by
  simp only [wir,fderiv_fun_mul hf hg,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

theorem wir_const_mul (i : I) (z : ℂ) (hf : DifferentiableAt ℝ f x) :
    wir i (fun y => z * f y) x = z * wir i f x := by
  rw [wir_mul i (differentiableAt_const z) hf,wir_const,zero_mul,zero_add]

omit [Fintype I] in
@[simp] theorem wir_apply (i j : I) (x : I → ℂ) :
    wir i (fun y => y j) x = if j = i then 1 else 0 := by
  rw [wir,(hasFDerivAt_apply j x).fderiv]
  by_cases hj : j = i
  · subst j
    simp [Complex.I_mul_I]
  · simp [hj]

@[simp] theorem wir_conj_apply (i j : I) (x : I → ℂ) :
    wir i (fun y => conj (y j)) x = 0 := by
  have ht := (Complex.conjCLE.hasFDerivAt (x := x j)).comp x
    (hasFDerivAt_apply (𝕜 := ℝ) j x)
  change wir i (Complex.conjCLE ∘ fun y : I → ℂ => y j) x = 0
  rw [wir,ht.fderiv]
  by_cases hj : j = i
  · subst j
    simp [Complex.I_mul_I]
  · simp [hj]

theorem wir_sum {J : Type} (i : I) (s : Finset J) {F : J → (I → ℂ) → ℂ}
    (h : ∀ j ∈ s, DifferentiableAt ℝ (F j) x) :
    wir i (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, wir i (F j) x := by
  simp only [wir,fderiv_fun_sum h,_root_.sum_apply,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]

theorem wir_prod {J : Type} [DecidableEq J] (i : I) (s : Finset J) {F : J → (I → ℂ) → ℂ}
    (h : ∀ j ∈ s, DifferentiableAt ℝ (F j) x) :
    wir i (fun y => ∏ j ∈ s, F j y) x =
      ∑ j ∈ s, wir i (F j) x * ∏ t ∈ s.erase j, F t x := by
  suffices DifferentiableAt ℝ (fun y => ∏ j ∈ s, F j y) x ∧
      wir i (fun y => ∏ j ∈ s, F j y) x =
      ∑ j ∈ s, wir i (F j) x * ∏ t ∈ s.erase j, F t x from this.2
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    obtain ⟨hd,he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hu := h a (mem_insert_self _ _)
    simp only [prod_insert ha,sum_insert ha,erase_insert ha]
    refine ⟨hu.mul hd,?_⟩
    rw [wir_mul i hu hd,he,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hj',prod_insert (show a ∉ s.erase j from fun he => ha (mem_of_mem_erase he))]
    ring

theorem wir_exp (i : I) (hf : DifferentiableAt ℝ f x) :
    wir i (fun y => Complex.exp (f y)) x = Complex.exp (f x) * wir i f x := by
  have ht := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  change wir i (Complex.exp ∘ f) x = _
  rw [wir,ht.fderiv,wir]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

theorem continuous_wir (i : I) (hf : ContDiff ℝ 1 f) : Continuous (wir i f) := by
  have hc := hf.continuous_fderiv (by simp)
  exact ((hc.clm_apply continuous_const).sub
    (continuous_const.mul (hc.clm_apply continuous_const))).div_const _

omit [Fintype I] in
theorem wir_off (i : I) (h : x ∉ tsupport f) : wir i f x = 0 := by
  exact (wir_congr i (notMem_tsupport_iff_eventuallyEq.mp h)).trans (wir_const i 0 x)

omit [Fintype I] in
theorem compact_wir (i : I) (hf : HasCompactSupport f) :
    HasCompactSupport (wir i f) :=
  HasCompactSupport.intro hf (fun _ hx => wir_off i hx)

end QuantumSwitch.Gaussian
