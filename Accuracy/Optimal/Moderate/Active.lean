import Accuracy.Optimal.Moderate.Protocol

/-!
# Pointwise error on the stripped active answers

The population test is two-sided. Four relative phases give a direct bound
on the squared distance between the two copies in one common purification.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {C : Protocol k n} {p ε : ℝ}
    {hp : 0 ≤ p} {hu : p ≤ 1} {A B : Location k n}

theorem ideal_population (hp : 0 ≤ p) (A B : Location k n) (b c : Bit) :
    population (ideal p A B) b (branch b A B).V c = p := by
  fin_cases b
  · have he (e : Private k × Private k) :
        readPair (ideal p A B) 0 B.V c e = fun r => chain p A.G B.G r e :=
      funext (ideal_zero p A B c e)
    change population (ideal p A B) 0 B.V c = p
    simp only [population,he,chain_weight hp]
  · have he (e : Private k × Private k) :
        readPair (ideal p A B) 1 A.V c e = fun r => chain p B.G A.G r e.swap :=
      funext (ideal_one p A B c e)
    change population (ideal p A B) 1 A.V c = p
    simp only [population,he]
    exact ((Equiv.prodComm _ _).sum_comp (fun e => weight (fun r => chain p B.G A.G r e))).trans
      (chain_weight hp B.G A.G)

theorem ideal_copy (p : ℝ) (A B : Location k n) (b c d : Bit) (e : Private k × Private k) :
    readPair (ideal p A B) b (branch b A B).V c e =
      readPair (ideal p A B) b (branch b A B).V d e := by
  funext r
  fin_cases b <;> simp [branch,ideal_zero,ideal_one]

theorem physical_population (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) :
    population (physicalKraus C (fills p A B)) b (branch b A B).V c =
      weight (stripped C p A B b c) := by
  rw [stripped_packed,packed_weight]
  rfl

theorem Correct.mass (h : Correct C hp hu A B ε) (b c : Bit) :
    |weight (stripped C p A B b c) - p| ≤ ε := by
  obtain ⟨Φ,hΦ,h⟩ := h
  have ht := test_effect h hΦ (ideal_map hp hu A B) (probe_weight b c)
    (detector_bound b (branch b A B).V c)
  have hs := test_effect h.symm (ideal_map hp hu A B) hΦ (probe_weight b c)
    (detector_bound b (branch b A B).V c)
  rw [population_test,population_test,ideal_population hp,physical_population] at ht hs
  exact abs_le.mpr ⟨by linarith only [hs],ht⟩

theorem Correct.upper (h : Correct C hp hu A B ε) (hε : ε ≤ p) (b c : Bit) :
    weight (stripped C p A B b c) ≤ 2 * p := by
  linarith only [(abs_le.mp (h.mass b c)).2,hε]

def copyTest (b : Bit) (V : Basis k) (c d : Bit) :=
  (detector b V c)ᴴ * detector b V d

omit [NeZero k] in
theorem copyTest_read {E : Type} [Fintype E] (K : E → CMatrix (Visible k))
    (b : Bit) (V : Basis k) (c d : Bit) :
    test K (probe k b c) (probe k b d) (copyTest b V c d) =
      ∑ e, overlap (readPair K b V c e) (readPair K b V d e) := by
  simp only [copyTest,test,← Matrix.mulVec_mulVec,adjoint_pair (detector b V c)ᴴ,
    Matrix.conjTranspose_conjTranspose,readPair]

theorem ideal_copyTest (hp : 0 ≤ p) (A B : Location k n) (b c d : Bit) :
    test (ideal p A B) (probe k b c) (probe k b d) (copyTest b (branch b A B).V c d) = p := by
  rw [copyTest_read]
  simp only [ideal_copy p A B b c d,overlap_self,← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (ideal_population hp A B b d)

theorem Correct.copies (h : Correct C hp hu A B ε) (b : Bit) :
    weight (stripped C p A B b 0 - stripped C p A B b 1) ≤ 10 * ε := by
  have h₀ := (abs_le.mp (h.mass b 0)).2
  have h₁ := (abs_le.mp (h.mass b 1)).2
  obtain ⟨Φ,hΦ,h⟩ := h
  have hd : Bound 1 (copyTest b (branch b A B).V 0 1) := by
    have hm := (detector_bound b (branch b A B).V 1).comp
      ((detector_bound b (branch b A B).V 0).adjoint (by norm_num)) (by norm_num)
    rwa [one_mul] at hm
  have ht := test_cross h.symm (ideal_map hp hu A B) hΦ (probe_weight b 0) (probe_weight b 1)
    (probe_orthogonal (by simp)) hd
  rw [ideal_copyTest hp,copyTest_read,← packed_pair (C := C),← stripped_packed,
    ← stripped_packed] at ht
  have hr := (Complex.re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  rw [weight_sub_re]
  linarith only [hr,h₀,h₁]

end QuantumSwitch.Accuracy.Optimal.Moderate
