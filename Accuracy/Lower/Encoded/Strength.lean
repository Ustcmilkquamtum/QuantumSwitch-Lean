import Accuracy.Lower.Encoded.Oracle

/-!
# Sequential singleton strengths and the remaining conditional success

The equalities concern amplitudes. They control off-diagonal operators
between different enabled sectors as well as ordinary probabilities.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

def shareA (P : Probability) (S : Mask) :=
  if S.1 then P.p * (if S.2 then 1-P.p else 1) else 0

def shareB (P : Probability) (S : Mask) :=
  if S.2 then P.p * (if S.1 then 1-P.p else 1) else 0

def strengthB (P : Probability) (S : Mask) := shareB P S / (1-shareA P S)

def attenuation (u : ℝ) : ℝ := Real.sqrt (1-u)

def residue (P : Probability) (S : Mask) :=
  attenuation (shareA P S) * attenuation (strengthB P S)

def fullMass (P : Probability) := 1 - 2*P.p + 2*P.p^2

variable {P : Probability}

theorem shareA_range (P : Probability) (S : Mask) : shareA P S ∈ Set.Icc 0 P.p := by
  have hp := P.nonneg
  have hq := P.le_one
  rcases S with ⟨s,t⟩
  cases s <;> cases t <;> simp [shareA,hp]
  constructor <;> nlinarith

theorem first_lt (h : P.p ≤ 1/4) (S : Mask) : 0 < 1-shareA P S := by
  linarith only [(shareA_range P S).2,h]

theorem strengthB_range (h : P.p ≤ 1/4) (S : Mask) :
    strengthB P S ∈ Set.Icc 0 P.p := by
  have hp := P.nonneg
  have hq := P.le_one
  have hx := first_lt h S
  rw [strengthB,Set.mem_Icc,div_le_iff₀ hx]
  constructor
  · apply div_nonneg _ hx.le
    rcases S with ⟨s,t⟩
    cases s <;> cases t <;> simp [shareB,hp]
    exact mul_nonneg hp (sub_nonneg.mpr hq)
  · rcases S with ⟨s,t⟩
    cases s <;> cases t <;> simp [shareA,shareB,hp]
    · exact mul_nonneg hp (sub_nonneg.mpr hq)
    · exact mul_le_mul_of_nonneg_left (by nlinarith) hp

theorem residue_sq (h : P.p ≤ 1/4) (S : Mask) :
    residue P S ^ 2 = 1 - shareA P S - shareB P S := by
  have hq := (strengthB_range h S).2.trans P.le_one
  unfold residue attenuation
  rw [mul_pow,Real.sq_sqrt (first_lt h S).le,Real.sq_sqrt (sub_nonneg.mpr hq),strengthB,
    mul_sub,mul_one,mul_div_cancel₀ _ (first_lt h S).ne']

theorem residue_full (h : P.p ≤ 1/4) : residue P both ^ 2 = fullMass P := by
  rw [residue_sq h]
  simp only [shareA,shareB,fullMass,both,ite_true]
  ring

theorem residue_nonneg (P : Probability) (S : Mask) : 0 ≤ residue P S :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem fullMass_le (h : P.p ≤ 1/4) : 1/2 ≤ fullMass P := by
  unfold fullMass
  linarith only [h,sq_nonneg P.p]

theorem small_conditional (h : P.p ≤ 1/4) : P.p^2/fullMass P ≤ 2*P.p^2 := by
  have hu := fullMass_le h
  rw [div_le_iff₀ (show 0 < fullMass P by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg P.p)]

def conditional (P : Probability) (h : P.p ≤ 1/4) : Probability where
  p := P.p^2 / fullMass P
  nonneg := div_nonneg (sq_nonneg _) (by linarith only [fullMass_le h])
  le_one := (small_conditional h).trans (by nlinarith [P.nonneg])

theorem amplitudeA (P : Probability) (S : Mask) :
    Real.sqrt (shareA P S) = coefficient P onlyA S := by
  rcases S with ⟨s,t⟩
  cases s <;> cases t <;>
    simp [onlyA,shareA,coefficient,Probability.coefficient,Probability.amplitude,
      Real.sqrt_mul P.nonneg,Probability.root,Probability.a]

theorem amplitudeB (h : P.p ≤ 1/4) (S : Mask) :
    Real.sqrt (strengthB P S) * attenuation (shareA P S) = coefficient P onlyB S := by
  rw [attenuation,← Real.sqrt_mul (strengthB_range h S).1,strengthB,
    div_mul_cancel₀ _ (first_lt h S).ne']
  rcases S with ⟨s,t⟩
  cases s <;> cases t <;>
    simp [onlyB,shareB,coefficient,Probability.coefficient,Probability.amplitude,
      Real.sqrt_mul P.nonneg,Probability.root,Probability.a,mul_comm]

theorem amplitude_both (h : P.p ≤ 1/4) (S : Mask) :
    (if S = both then (conditional P h).root else 0) * residue P S = coefficient P both S := by
  by_cases hS : S = both
  · subst S
    rw [ite_eq_left rfl,coefficient,P.coefficient_both]
    have h₁ := (conditional P h).root_nonneg
    have h₂ := residue_nonneg P both
    apply (sq_eq_sq₀ (mul_nonneg h₁ h₂) P.nonneg).mp
    rw [mul_pow,Probability.root_sq,residue_full h,conditional]
    exact div_mul_cancel₀ _ (by linarith only [fullMass_le h])
  · have hf : ¬allows S both := by
      rcases S with ⟨s,t⟩
      cases s <;> cases t <;> simp [both,allows] at *
    rw [ite_eq_right hS,zero_mul,coefficient,P.coefficient_forbidden hf]

theorem amplitude_none (h : P.p ≤ 1/4) (S : Mask) :
    (if S = both then (conditional P h).a else 1) * residue P S = coefficient P neither S := by
  have hu : 0 ≤ coefficient P neither S := by
    rcases S with ⟨s,t⟩
    cases s <;> cases t <;>
      simp [coefficient,neither,Probability.coefficient,Probability.amplitude,P.a_nonneg,
        mul_self_nonneg]
  have hv : 0 ≤ if S = both then (conditional P h).a else 1 :=
    iteInduction (fun _ => (conditional P h).a_nonneg) (fun _ => zero_le_one)
  apply (sq_eq_sq₀ (mul_nonneg hv (residue_nonneg P S)) hu).mp
  rw [mul_pow]
  by_cases hS : S = both
  · subst S
    rw [ite_eq_left rfl,Probability.a_sq,residue_full h,conditional,sub_mul,one_mul,
      div_mul_cancel₀ _ (show fullMass P ≠ 0 by linarith only [fullMass_le h])]
    change fullMass P - P.p^2 = (P.a * P.a)^2
    rw [← sq,P.a_sq,fullMass]
    ring
  · rw [ite_eq_right hS,one_pow,one_mul,residue_sq h]
    rcases S with ⟨s,t⟩
    cases s <;> cases t <;> simp [both,neither,shareA,shareB,coefficient,
      Probability.coefficient,Probability.amplitude,P.a_sq] at *

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
