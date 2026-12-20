import Accuracy.Allocation.Physical.Positive
import Accuracy.Allocation.Test.Selection

/-!
# The eN version of the positive selection bound

Keep the exact probability of one specified marked call. The comparison
is a completely positive order inequality, so a spectator, an input tag,
and a final positive test can all be retained.
-/

open Matrix QIT Finset Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

theorem one_mark_weight {N : ℕ} (hN : 0 < N) :
    1 ≤ exp 1 * (N:ℝ) * ((1/N) * (1-1/N)^(N-1)) := by
  have hn : 0 < (N:ℝ) := by positivity
  rw [← mul_assoc,mul_assoc _ (N:ℝ),mul_div_cancel₀ _ hn.ne',mul_one]
  by_cases h : N = 1
  · subst N
    simp
  have h₀ : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ)-1 := sub_pos.mpr h₀
  have h₁ : (1 / ((N:ℝ)-1) + 1)^(N-1) ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_sub hN,Nat.cast_one,mul_div_cancel₀ _ hp.ne']
  have h₂ : 0 ≤ 1-1/(N:ℝ) := sub_nonneg.mpr (by rw [div_le_iff₀ hn,one_mul]; exact h₀.le)
  have h₃ : (1 / ((N:ℝ)-1) + 1) * (1-1/(N:ℝ)) = 1 := by
    field_simp
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₂ (N-1)))
  rw [← mul_pow,h₃,one_pow]

theorem one_mark_probability {N : ℕ} (hN : 0 < N) :
    1 / (exp 1 * N) ≤ (1/(N:ℝ)) * (1-1/(N:ℝ))^(N-1) :=
  (div_le_iff₀' (by positivity)).mpr (one_mark_weight hN)

variable {T : Register} {M N : ℕ} (c : SwitchCircuit T M N) (A : Channel T T)
    (hN : 0 < N)

theorem exact_one_mark (D : Channel T T) :
    ((1/(N:ℝ)) * (1-1/(N:ℝ))^(N-1)) • MatrixMap.choi (selected c A.map D.map) ≤
      MatrixMap.choi (c.output A (mixture (T := T) hN D)).map := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have ht : 1/(N:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by
    rw [div_le_iff₀ (by positivity),one_mul]; exact hn⟩
  have hs := Events.one_hit (chooser_blend c A hN D) ht (chooser_pos c A) Finset.univ
  have hx : Events.family (N := N) (Channel.idChannel T) D (mixture (T := T) hN D)
      Finset.univ ∅ = fun _ => mixture (T := T) hN D := by funext i; simp [Events.family]
  rw [hx,Finset.card_univ,Fintype.card_fin,← selected_choi] at hs
  refine hs.trans_eq ?_
  apply congrArg (choiLinear T)
  apply Circuit.run_congr
  rintro (_|_) _ <;> rfl

theorem sharp_choi (D : Channel T T) :
    MatrixMap.choi (selected c A.map D.map) ≤
      (exp 1*(N:ℝ)) • MatrixMap.choi (c.output A (mixture (T := T) hN D)).map := by
  have hp := (selected_cp c A D.map D.completelyPositive).nonneg
  have hf := smul_le_smul_of_nonneg_right (one_mark_weight hN) hp
  rw [one_smul,mul_smul] at hf
  exact hf.trans (smul_le_smul_of_nonneg_left (exact_one_mark c A hN D) (by positivity))

theorem sharp_positive (D : Channel T T) (B : MatrixMap T T)
    (hb : MatrixMap.IsCompletelyPositive (D.map-B)) :
    MatrixMap.IsCompletelyPositive
      (((exp 1*(N:ℝ):ℝ):ℂ) • (c.output A (mixture (T := T) hN D)).map - selected c A.map B) := by
  have hs : selected c A.map D.map - selected c A.map B =
      selected c A.map (D.map-B) := by
    rw [sub_eq_iff_eq_add]
    simp only [selected,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← onlyB_add c A i (D.map-B) B,sub_add_cancel]
  have he := selected_cp c A _ hb
  rw [← hs] at he
  have hx : MatrixMap.choi (selected c A.map B) ≤ MatrixMap.choi (selected c A.map D.map) := by
    apply sub_nonneg.mp
    change 0 ≤ choiLinear T _ - choiLinear T _
    rw [← map_sub]
    exact he.nonneg
  have h := sub_nonneg.mpr (hx.trans (sharp_choi c A hN D))
  rw [← Complex.coe_smul] at h
  change 0 ≤ ((exp 1*(N:ℝ):ℝ):ℂ) • choiLinear T _ - choiLinear T _ at h
  rw [← map_smul,← map_sub] at h
  exact h.posSemidef

variable {I R Y U : Type} [Fintype I] [Fintype R] [DecidableEq R] [Fintype Y] [Fintype U]
    {H : History} {Q : SlotsMap I T H} {ε : ℝ} {A c}

/-- Equation (alloc-positive), with any contraction B as the test amplitude. -/
theorem sharp_selection (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (D : Channel T T) (K : U → CMatrix T)
    (hd : MatrixMap.IsCompletelyPositive (D.map - MatrixMap.ofKraus K))
    (P : Matrix T.controlled R ℂ) (hp : mass P = 1)
    (B : Matrix Y (R × T.controlled) ℂ) (hb : ‖B‖ ≤ 1) :
    1 / (exp 1 * (N:ℝ)) * (∑ j, ∑ w, ∑ l, mass (B * col (Q j w (K l) * P))) ≤
      value P B (c.output A (mixture (T := T) hN D)).map ∧
    value P B (c.output A (mixture (T := T) hN D)).map ≤
      value P B (qSwitch A (mixture (T := T) hN D)).map + ε := by
  refine ⟨?_,test_close (hs A _) P hp B hb⟩
  have h₁ := lower_value (T := T) P B (hQ K)
  rw [value_kraus] at h₁
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,slotKraus] at h₁
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact h₁.trans (dominated P B (sharp_positive c A hN D _ hd))

/-- The positive effect formulation. No restriction is placed on the finite
spectator R or on the entanglement encoded by the normalized input P. -/
theorem sharp_effect (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (D : Channel T T) (K : U → CMatrix T)
    (hd : MatrixMap.IsCompletelyPositive (D.map - MatrixMap.ofKraus K))
    (P : Matrix T.controlled R ℂ) (hp : mass P = 1)
    (E : CMatrix (R × T.controlled)) (he : 0 ≤ E) (he' : E ≤ 1) :
    1 / (exp 1 * (N:ℝ)) * (∑ j, ∑ w, ∑ l,
      mass (CFC.sqrt E * col (Q j w (K l) * P))) ≤
      (E * Cut.reference (c.output A (mixture (T := T) hN D)).map P).trace.re ∧
    (E * Cut.reference (c.output A (mixture (T := T) hN D)).map P).trace.re ≤
      (E * Cut.reference (qSwitch A (mixture (T := T) hN D)).map P).trace.re + ε := by
  have hx : (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
    rw [sqrt_adjoint,CFC.sqrt_mul_sqrt_self _ he]
  have hb : ‖CFC.sqrt E‖ ≤ 1 := by
    rwa [TwoSided.opNorm_le_one_iff_gram_le_one,hx]
  simpa only [value,hx] using sharp_selection hN hs hQ D K hd P hp (CFC.sqrt E) hb

end QuantumSwitch.Accuracy.Allocation.Test
