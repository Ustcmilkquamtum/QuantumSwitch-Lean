import QuantumSwitch.Haar.Sections
import QuantumSwitch.Haar.Fibers

/-! # Joint residual estimate for a pair of conjugate frame entries -/

open QIT Finset MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype K] [DecidableEq K] {ι : K ↪ E} {f a b p : Cont E}

theorem Square.test (h : Square ι f a b p) (q : BiPoly E K) :
    bip (ev ι q) f = bip (ev ι q) p := by
  have h₁ : bip (ev ι q) (f-a) = 0 := by
    rw [bipL_eq]
    have hz (V : Frame E) : pairing (fun U => ev ι q (U,V)) (fun U => (f-a) (U,V)) = 0 := by
      have he : (fun U => ev ι q (U,V)) = evaluate ι (fixR (cols ι V) q) := by
        funext U
        rw [ev_apply,evaluate,value_fixR]
      rw [he]
      exact (h.left V).test _
    simp_rw [hz]
    exact integral_zero _ _
  have h₂ : bip (ev ι q) (a-p) = 0 := by
    rw [bipR_eq]
    have hz (U : Frame E) : pairing (fun V => ev ι q (U,V)) (fun V => (a-p) (U,V)) = 0 := by
      have he : (fun V => ev ι q (U,V)) = evaluate ι (fixL (cols ι U) q) := by
        funext V
        rw [ev_apply,evaluate,value_fixL]
      rw [he]
      exact (h.right' U).test _
    simp_rw [hz]
    exact integral_zero _ _
  rw [bip_sub] at h₁ h₂
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂)

def Reads (ι : K ↪ E) (n : ℕ) (f : Func E) (G : K → E → Func E) : Prop :=
  ∃ F : K → E → Poly E K, (∀ i a, (F i a).IsHomogeneous n) ∧ f = contraction ι F ∧
    ∀ i a, G i a = evaluate ι (F i a)

theorem Projects.reads {F : K → E → Func E} {g h : Func E} {n : ℕ}
    (hp : Projects ι g h) (hd : Fintype.card K < Fintype.card E) (hr : Reads ι n g F) :
    gap E K * mass (g-h) ≤ ∑ i, ∑ r, mass (F i r) := by
  obtain ⟨G,hG,he,hf⟩ := hr
  simp only [hf]
  exact hp.estimate hd hG he

theorem integrate_gap {A B : Type} [Fintype A] [Fintype B] {D : ℝ}
    {x : Frame E → ℝ} {y : A → B → Frame E → ℝ}
    (hx : Integrable x unitaryHaarMeasure) (hy : ∀ i a, Integrable (y i a) unitaryHaarMeasure)
    (h : ∀ U, D * x U ≤ ∑ i, ∑ a, y i a U) :
    D * (∫ U, x U ∂unitaryHaarMeasure) ≤
      ∑ i, ∑ a, ∫ U, y i a U ∂unitaryHaarMeasure := by
  have hi (i : A) : Integrable (fun U => ∑ a, y i a U) unitaryHaarMeasure :=
    integrable_finsetSum _ fun a _ => hy i a
  rw [← integral_const_mul]
  simp_rw [← integral_finsetSum univ (fun a _ => hy _ a)]
  rw [← integral_finsetSum univ (fun i _ => hi i)]
  exact integral_mono (hx.const_mul _) (integrable_finsetSum _ fun i _ => hi i) h

theorem Square.bound (h : Square ι f a b p) (hd : Fintype.card K < Fintype.card E)
    {n m : ℕ} (G H : K → E → Cont E)
    (hl : ∀ V, Reads ι n (fun U => f (U,V)) (fun i a U => G i a (U,V)))
    (hr : ∀ U, Reads ι m (fun V => f (U,V)) (fun i a V => H i a (U,V))) :
    gap E K * ‖embedL E (f-p)‖^2 ≤
      (∑ i, ∑ r, ‖embedL E (G i r)‖^2) + ∑ i, ∑ r, ‖embedL E (H i r)‖^2 := by
  have hg : 0 < gap E K := sub_pos.mpr (by exact_mod_cast hd)
  refine (mul_le_mul_of_nonneg_left h.loss hg.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · simp_rw [massL_eq]
    exact integrate_gap (massL_int (f-a)) (fun i r => massL_int (G i r))
      (fun V => (h.left V).reads hd (hl V))
  simp_rw [massR_eq]
  exact integrate_gap (massR_int (f-b)) (fun i r => massR_int (H i r))
    (fun U => (h.right U).reads hd (hr U))

end QuantumSwitch.Haar
