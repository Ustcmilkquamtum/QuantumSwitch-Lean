import Accuracy.Optimal.Precision.Comparison
import Accuracy.Optimal.Precision.Ideal

/-!
# Control and tag alignment, including the answer residuals

All statements compare vectors in the same physical environment.
No purification may be chosen separately for a control or a tag.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def orient (O : Angles k K) (a : Tag K) (c : Bit) : CMatrix (Pair k) :=
  Matrix.of fun p q => conj ((O (angle a c)).val p q)

theorem orient_bound (O : Angles k K) (a : Tag K) (c : Bit) : Bound 1 (orient O a c) :=
  (iso_bound (Matrix.mem_unitaryGroup_iff'.mp (O (angle a c)).property)).conjugate

theorem rotated_one (G : Geometry k) (c : Bit) (p : Pair k) :
    rotated G 1 c p = G.recVec c p.1 p.2 := by
  simp [rotated,Matrix.one_apply,apply_ite (starRingEnd ℂ), ite_smul]

variable [NeZero K]

@[simp] theorem angle_ref (c : Bit) : angle ((0,0) : Tag K) c = 0 := by simp [angle]

theorem private_rotate (G : Geometry k) (O : Angles k K) (hO : O 0 = 1)
    (a : Tag K) (c : Bit) (e : Env k K) (p : Pair k) :
    privateA G O a c p.1 p.2 e =
      ∑ q : Pair k, orient O a c p q * privateA G O (0,0) c q.1 q.2 e := by
  rcases e with ⟨f,r|r⟩
  · by_cases hf : f = none
    · simp only [privateA, ite_eq_left hf, angle_ref, hO, rotated_one, left, Sum.elim_inl]
      simp [rotated, orient, Finset.sum_apply]
    · simp [privateA,hf]
  · simp [privateA,left]

theorem success_rotate (G : Geometry k) (O : Angles k K) (hO : O 0 = 1)
    (a : Tag K) (c : Bit) (e : Joint k K) :
    success G O a c e = orient O a c *ᵥ success G O (0,0) c e := by
  funext p
  rw [success,private_rotate G O hO a c e.1 p]
  simp only [Matrix.mulVec,dotProduct,success,Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [NeZero k] {n : ℕ} {ε : ℝ} {C : Circuit k K n}

def f (C : Circuit k K n) (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (a : Tag K) (c : Bit) := decode (source C G O F) (a,0,c) (upper a F c)ᴴ

def g (C : Circuit k K n) (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (a : Tag K) (c : Bit) := decode (source C G O F) (a,0,c) (lower a F c)ᴴ

def j (C : Circuit k K n) (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (a : Tag K) (c : Bit) := decode (source C G O F) (a,1,c) (other a F c)ᴴ

/-- Apply an endpoint matrix without touching any environment index. -/
def endpoint {E : Type} (A : CMatrix (Pair k)) (u : E × Pair k → ℂ) (p : E × Pair k) :=
  (A *ᵥ fun r => u (p.1,r)) p.2

omit [NeZero k] [NeZero K] in
theorem endpoint_decode {E : Type} (A : CMatrix (Pair k)) (u : E → CMatrix (WireOut k K))
    (p : Trial K) (L : Matrix (Pair k) (External k K) ℂ) :
    endpoint A (decode u p L) = decode u p (A * L) := by
  funext y
  rw [decode, ← Matrix.mulVec_mulVec]
  rfl

theorem Simulates.residualAB (h : Simulates C ε)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K) (c : Bit) :
    weight (decode (source C G O F) (a,0,c) (complementAB a F c)) ≤ ε := by
  obtain ⟨Φ,hΦ,hq⟩ := h.apply G O F
  apply decoded_zero hq hΦ (ideal_map G O F) _ (complementAB_bound a F c)
  funext ⟨e,p⟩
  simp only [decode, input, ideal_AB, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    complementAB_upper, complementAB_lower, Matrix.zero_mulVec, zero_add, Pi.zero_apply]

theorem Simulates.residualBA (h : Simulates C ε)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K) (c : Bit) :
    weight (decode (source C G O F) (a,1,c) (complementBA a F c)) ≤ ε := by
  obtain ⟨Φ,hΦ,hq⟩ := h.apply G O F
  apply decoded_zero hq hΦ (ideal_map G O F) _ (complementBA_bound a F c)
  funext ⟨e,p⟩
  simp only [decode, input, ideal_BA, Matrix.mulVec_mulVec, complementBA_other,
    Matrix.zero_mulVec, Pi.zero_apply]

theorem Simulates.controls (h : Simulates C ε) (hε : 0 ≤ ε)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) (a : Tag K) (c : Bit) :
    weight (g C G O F a c - endpoint (bell 2 • swap k) (j C G O F a c)) ≤ 16*ε := by
  obtain ⟨Φ,hΦ,hq⟩ := h.apply G O F
  rw [g,j,endpoint_decode]
  have hu : Bound 1 (bell 2 • swap k) := by
    apply ((iso_bound (swap_iso k)).scalar (bell 2)).mono
    rw [bell_norm_sq]
    norm_num
  have hv := (iso_bound (other_iso a F c)).adjoint (by norm_num)
  apply decode_agreement hq hε hΦ (ideal_map G O F) _ _
    ((iso_bound (lower_iso a F c)).adjoint (by norm_num))
    (by simpa using hv.comp hu (by norm_num))
  funext ⟨e,p⟩
  simp only [decode, input, ← Matrix.mulVec_mulVec, ideal_lower, ideal_other,
    Matrix.smul_mulVec, failure_eq]

theorem Simulates.tags (h : Simulates C ε) (hε : 0 ≤ ε)
    (G : Geometry k) (O : Angles k K) (hO : O 0 = 1) (F : Frames k K)
    (a : Tag K) (c : Bit) :
    weight (f C G O F a c - endpoint (orient O a c) (f C G O F (0,0) c)) ≤ 16*ε := by
  obtain ⟨Φ,hΦ,hq⟩ := h.apply G O F
  rw [f,f,endpoint_decode]
  have hv := (iso_bound (upper_iso (0,0) F c)).adjoint (by norm_num)
  apply decode_agreement hq hε hΦ (ideal_map G O F) _ _
    ((iso_bound (upper_iso a F c)).adjoint (by norm_num))
    (by simpa using hv.comp (orient_bound O a c) (by norm_num))
  funext ⟨e,p⟩
  simp only [decode, input, ← Matrix.mulVec_mulVec, ideal_upper]
  rw [success_rotate G O hO a c e]

end QuantumSwitch.Accuracy.Optimal.Precision
