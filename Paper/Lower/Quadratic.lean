import Paper.Lower.Estimate.Obstruction
import Paper.Lower.Estimate.Scalar
import Paper.Lower.Environment.Random
import QuantumSwitch.Gaussian.MeanCap
import QuantumSwitch.Haar.Gram

/-! # S3.4. Quadratic query lower bound at each fixed error below one half -/

noncomputable section
namespace QuantumSwitch.Paper.Lower

variable {ε : ℝ}

theorem circuit_tests {T : Register} {M N : ℕ} (C : SwitchCircuit T M N) (hs : C.Simulates ε) :
    Estimate.Tested ε Haar.gramConstant 65536 2560024 (Fintype.card T) (M+N) := by
  intro r j t hr hd ha
  have hrt : 0 < r := by omega
  let : Nonempty T := Fintype.card_pos_iff.mp (hrt.trans_le hd)
  let : Nonempty (Fin r) := ⟨⟨0,hrt⟩⟩
  let ι : T ↪ T × Fin r := ⟨fun x => (x,⟨0,hrt⟩),fun _ _ h => congrArg Prod.fst h⟩
  let e : Fin r ↪ T := (Fin.castLEEmb hd).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin r ↪ T × T := ⟨fun i => (e i,e i),fun _ _ h => e.injective (congrArg Prod.fst h)⟩
  have hr' : 1000 ≤ Fintype.card (Fin r) := by simpa using hr
  have hd' : Fintype.card (Fin r) ≤ Fintype.card T := by simpa using hd
  have ha' : Estimate.Admissible ε t t 65536 (Fintype.card T) (Fintype.card (Fin r)) (M+N) j :=
    by simpa using ha
  have h := Estimate.scalar C hs le_rfl ι ρ ha' (Gaussian.orbit_bounds ι hr' hd')
    (Cgram := Haar.gramConstant) (Haar.gram_order ι hd') (Environment.haar_measurable ι _)
    (Environment.haar_bad ι hr' hd' le_rfl)
  simpa only [Fintype.card_fin] using h

theorem quadratic (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      ∀ {M N : ℕ} (C : SwitchCircuit T M N), C.Simulates ε →
        c * (Fintype.card T : ℝ)^2 ≤ ((M+N : ℕ) : ℝ) := by
  obtain ⟨c,hc,d₀,hl⟩ := Estimate.uniform Haar.gramConstant 65536 2560024 h₀.le h₁
  refine ⟨c,hc,d₀,?_⟩
  intro T hd M N C hs
  exact hl _ hd _ (circuit_tests C hs)

theorem quadratic_cost (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      (⌈c * (Fintype.card T : ℝ)^2⌉₊ : ℕ∞) ≤ Q T ε := by
  obtain ⟨c,hc,d₀,hl⟩ := quadratic h₀ h₁
  refine ⟨c,hc,d₀,?_⟩
  intro T hd
  apply le_minimumCost_iff.mpr
  rintro _ ⟨M,N,rfl,C,hC⟩
  exact Nat.ceil_le.mpr (hl T hd C hC)

end QuantumSwitch.Paper.Lower
