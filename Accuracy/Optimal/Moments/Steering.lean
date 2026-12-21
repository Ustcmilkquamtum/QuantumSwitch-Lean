import Accuracy.Optimal.Moments.Axes
import QuantumSwitch.Gaussian.OperatorNet

/-!
# Selecting a source direction after a measurement

A different direction can be used on each outcome. Only the error term
is summed over the net. The leading term pays once for all outcomes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Gaussian
open scoped ComplexConjugate

variable {k : ℕ} {Y : Type} [Fintype Y]

def Anti (f : (Fin k → ℂ) → Y → ℂ) : Prop :=
  (∀ u v, f (u+v) = f u + f v) ∧ (∀ (a : ℂ) v, f (a • v) = conj a • f v)

def reflect (x : Vec (Fin k)) : Fin k → ℂ := fun i => conj (x.ofLp i)

theorem reflect_weight (x : Vec (Fin k)) : weight (reflect x) = ‖x‖^2 := by
  unfold reflect
  rw [weight_conj,← weight_l2]
  rfl

theorem Anti.net {f : (Fin k → ℂ) → Y → ℂ} (hf : Anti f)
    {s : Finset (Vec (Fin k))} (hs : TestNet s) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ x ∈ s, weight (f (reflect x)) ≤ b)
    {v : Fin k → ℂ} (hv : weight v = 1) : weight (f v) ≤ 4*b := by
  let L : Vec (Fin k) →ₗ[ℂ] Vec Y :=
    { toFun := fun x => (EuclideanSpace.equiv Y ℂ).symm (f (reflect x))
      map_add' := by
        intro x y
        rw [show reflect (x+y) = reflect x + reflect y by ext; simp [reflect],hf.1,map_add]
      map_smul' := by
        intro a x
        rw [show reflect (a • x) = conj a • reflect x by ext; simp [reflect],hf.2,map_smul]
        simp }
  let R := L.toContinuousLinearMap
  have hL (x) : ‖R x‖^2 = weight (f (reflect x)) := weight_l2 _
  have ht : ‖R‖ ≤ 2*Real.sqrt b := by
    apply hs.bound R (Real.sqrt_nonneg _)
    intro x hx
    exact Real.le_sqrt_of_sq_le ((hL x).le.trans (he x hx))
  let u := (EuclideanSpace.equiv (Fin k) ℂ).symm (fun i => conj (v i))
  have hu : reflect u = v := by ext; simp [reflect,u]
  have hn : ‖u‖ = 1 := by
    have heq : ‖u‖^2 = 1 := by rw [← reflect_weight,hu,hv]
    nlinarith [norm_nonneg u]
  have hp := R.le_opNorm u
  rw [hn,mul_one] at hp
  have ha := pow_le_pow_left₀ (norm_nonneg _) (hp.trans ht) 2
  rw [hL,hu,mul_pow,Real.sq_sqrt hb] at ha
  norm_num at ha
  exact ha

variable {Z : Type} [Fintype Z] {W : Z → Type} [∀ z, Fintype (W z)]

theorem steering (F : (z : Z) → (Fin k → ℂ) → W z → ℂ)
    (hF : ∀ z, Anti (F z)) (v : Z → Fin k → ℂ) (hv : ∀ z, weight (v z) = 1)
    (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (err : Z → (Fin k → ℂ) → ℝ) (herr : ∀ z u, weight u = 1 → 0 ≤ err z u)
    (hb : ∀ z u, weight u = 1 → weight (F z u) ≤ p z + err z u)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ u, weight u = 1 → ∑ z, err z u ≤ δ) :
    ∑ z, weight (F z (v z)) ≤ 4 * ((∑ z, p z) + 9^(2*k) * δ) := by
  obtain ⟨s,hs,hcard⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hcard
  have hw (x) (hx : x ∈ s) : weight (reflect x) = 1 := by
    rw [reflect_weight,hs.unit _ hx,one_pow]
  calc
    _ ≤ ∑ z, 4 * (p z + ∑ x ∈ s, err z (reflect x)) := by
      refine Finset.sum_le_sum fun z _ => (hF z).net hs
        (add_nonneg (hp z) (Finset.sum_nonneg (fun x hx => herr z _ (hw x hx)))) ?_ (hv z)
      intro x hx
      exact (hb z _ (hw x hx)).trans (add_le_add_right
        (Finset.single_le_sum (f := fun t => err z (reflect t)) (fun t ht =>
          herr z _ (hw _ ht)) hx) _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := s)]
      have hh := Finset.sum_le_sum (s := s) fun x hx => he _ (hw x hx)
      rw [Finset.sum_const,nsmul_eq_mul] at hh
      have hc : (s.card : ℝ) ≤ 9^(2*k) := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hh.trans
        (mul_le_mul_of_nonneg_right hc hd)) _) (by norm_num)

end QuantumSwitch.Accuracy.Optimal.Moments
