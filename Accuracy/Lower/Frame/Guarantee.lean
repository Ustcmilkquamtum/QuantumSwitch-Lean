import Accuracy.Lower.Frame.ControlTest

/-!
# Consequences of complete error for the frame protocol

No input-dependent choice of purification is needed. The same
physical histories work for all four Bell probes and for their
relative-phase superpositions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {C : Protocol k n} {ε : ℝ}

namespace Location

def SimulatesPair (C : Protocol k n) (A B : Location k n) (ε : ℝ) :=
  ∃ Φ : Channel (Visible k) (Visible k),
    Φ.map = MatrixMap.ofKraus (physicalKraus C (B.family A)) ∧
    CompleteBound Φ (qSwitch (A.G.channel A.V) (B.G.channel B.V)) ε

variable {A B : Location k n}

theorem weight_reduced (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    weight (reduced C B A b c) ≤ 1 :=
  (compress_bound b B.V c _).trans (trajectory_weight C (B.base A) b c).le

theorem residual_exact (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    weight (residual C b B.V c (trajectory C (B.family A) b c)) =
      1 - population (physicalKraus C (B.family A)) b B.V c := by
  have hw : weight (trajectory C (B.family A) b c) = 1 := trajectory_weight C (B.base A) b c
  rw [residual_weight_eq,hw,population_physical]
  rfl

theorem SimulatesPair.first (h : SimulatesPair C A B ε) : AccurateFrame C B A 0 ε := by
  obtain ⟨Φ,hΦ,h⟩ := h
  intro c
  have ht := test_effect h.symm (ideal_map A B) hΦ (probe_weight 0 c) (detector_bound 0 B.V c)
  rw [population_test,population_test,population_zero] at ht
  rw [residual_exact]
  exact ht

theorem SimulatesPair.second (h : SimulatesPair C A B ε) (he : A.family B = B.family A) :
    AccurateFrame C A B 1 ε := by
  obtain ⟨Φ,hΦ,h⟩ := h
  intro c
  have ht := test_effect h.symm (ideal_map A B) hΦ (probe_weight 1 c) (detector_bound 1 A.V c)
  rw [population_test,population_test,population_one] at ht
  rw [residual_exact,he]
  exact ht

theorem SimulatesPair.both (h : SimulatesPair C A B ε) (he : A.family B = B.family A) :
    Aligned C A B ε := by
  obtain ⟨Φ,hΦ,h⟩ := h
  intro c
  have hd : Bound 1 ((detector 0 B.V c)ᴴ * reverseDetector 1 A.V c) := by
    have hm := (reverseDetector_bound 1 A.V c).comp
      ((detector_bound 0 B.V c).adjoint (by norm_num)) (by norm_num)
    rwa [one_mul] at hm
  have ht := test_cross h.symm (ideal_map A B) hΦ (probe_weight 0 c) (probe_weight 1 c)
    (probe_orthogonal (by simp)) hd
  rw [coherence_test,coherence_test,coherence_ideal,coherence_physical C c he] at ht
  have hr := (Complex.re_le_norm _).trans ht
  have hε := (norm_nonneg _).trans ht
  rw [Complex.sub_re,Complex.one_re] at hr
  rw [weight_sub_re,exchange_weight]
  linarith only [hr,hε,weight_reduced C B A 0 c,weight_reduced C A B 1 c]

theorem SimulatesPair.accurate (h : SimulatesPair C A B ε)
    (hAB : Disjoint A.slots B.slots) (hu : A.slots ∪ B.slots = Finset.univ) :
    Accurate C A B ε := by
  have he := family_swap hAB hu
  exact ⟨h.first,h.second he,h.both he⟩

theorem average_bound (hk : k^2 ≤ n) (hAB : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ)
    {P D : CMatrix (Pair k)} {I : Finset (Pair k)}
    (hI : SymmetricMask I) (hp : Bound 1 P) (hd : Bound 1 D)
    (hzA : A.G.Z * P = 0) (hzB : B.G.Z * D = 0)
    (he : ∀ U V, SimulatesPair C (A.frame U) (B.frame V) ε) :
    ‖average C A B I P D‖ ≤ 3072 * errorScale n k ε :=
  mixed_upper hk hAB hI hp hd hzA hzB
    (fun U V => (he U V).accurate hAB hu)

end Location
end QuantumSwitch.Accuracy.Lower.Frame
