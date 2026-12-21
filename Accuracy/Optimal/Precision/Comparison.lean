import Accuracy.Optimal.Precision.Endpoint

/-!
# Quantitative comparisons on a common purification

The two tests may have different visible decoders. Their domains have
the same input reference. A comparison between different probes uses
polarization on the corresponding off-diagonal block.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev Trial (K : ℕ) := Tag K × Bit × Bit

def input (k : ℕ) (p : Trial K) : External k K → ℂ := initial k p.1 p.2.1 p.2.2

section

variable {X E I : Type} [Fintype X] [Fintype E] [Fintype I]
    {Φ Ψ : Channel (WireOut k K) (WireOut k K)}
    {A : E → CMatrix (WireOut k K)} {D : I → CMatrix (WireOut k K)} {ε : ℝ}

def decode (A : E → CMatrix (WireOut k K)) (p : Trial K)
    (L : Matrix X (External k K) ℂ) (y : E × X) : ℂ :=
  (L *ᵥ runVec A (input k p) y.1) y.2

theorem decode_pair (A : E → CMatrix (WireOut k K)) (p q : Trial K)
    (L M : Matrix X (External k K) ℂ) :
    overlap (decode A p L) (decode A q M) = test A (input k p) (input k q) (Lᴴ * M) := by
  simp only [test, ← Matrix.mulVec_mulVec, adjoint_pair Lᴴ, Matrix.conjTranspose_conjTranspose]
  rw [overlap, Fintype.sum_prod_type]
  rfl

theorem decode_control [NeZero k] (h : CompleteBound Φ Ψ ε) (hε : 0 ≤ ε)
    (hA : Φ.map = MatrixMap.ofKraus A) (hD : Ψ.map = MatrixMap.ofKraus D)
    (p q : Trial K) {L M : Matrix X (External k K) ℂ}
    (hL : Bound 1 L) (hM : Bound 1 M) :
    ‖overlap (decode A p L) (decode A q M) - overlap (decode D p L) (decode D q M)‖ ≤ 4*ε := by
  have hN : Bound 1 (Lᴴ * M) := by
    simpa using hM.comp (hL.adjoint (by norm_num)) (by norm_num)
  have hp : weight (input k p) = 1 := initial_weight _ _ _
  have hq : weight (input k q) = 1 := initial_weight _ _ _
  rw [decode_pair, decode_pair]
  by_cases he : p = q
  · subst q
    exact (test_distance h hA hD hp hN).trans (by linarith)
  · exact test_cross h hA hD hp hq (initial_disjoint he) hN

theorem decode_agreement [NeZero k] (h : CompleteBound Φ Ψ ε) (hε : 0 ≤ ε)
    (hA : Φ.map = MatrixMap.ofKraus A) (hD : Ψ.map = MatrixMap.ofKraus D)
    (p q : Trial K) {L M : Matrix X (External k K) ℂ}
    (hL : Bound 1 L) (hM : Bound 1 M) (he : decode D p L = decode D q M) :
    weight (decode A p L - decode A q M) ≤ 16*ε := by
  have hxx := decode_control h hε hA hD p p hL hL
  have hxy := decode_control h hε hA hD p q hL hM
  have hyx := decode_control h hε hA hD q p hM hL
  have hyy := decode_control h hε hA hD q q hM hM
  rw [he] at hxx hxy hyx
  have hw := residual_weight (x := decode A p L) (y := decode A q M)
    (z := 1) (δ := 4*ε) (C := overlap (decode D q M) (decode D q M)) (by simp)
    (by simpa using hxx) (by simpa using hxy) (by simpa using hyx) hyy
  rw [one_smul] at hw
  linarith only [hw]

theorem decoded_zero [NeZero k] (h : CompleteBound Φ Ψ ε)
    (hA : Φ.map = MatrixMap.ofKraus A) (hD : Ψ.map = MatrixMap.ofKraus D)
    (p : Trial K) {L : Matrix X (External k K) ℂ}
    (hL : Bound 1 L) (he : decode D p L = 0) : weight (decode A p L) ≤ ε := by
  have ht := test_effect h hA hD (show weight (input k p) = 1 from initial_weight _ _ _) hL
  rw [← decode_pair, ← decode_pair, he, overlap_self, overlap_self, weight_zero,
    Complex.ofReal_zero, Complex.zero_re, sub_zero, Complex.ofReal_re] at ht
  exact ht

end

set_option synthInstance.maxSize 512

def complementAB (a : Tag K) (F : Frames k K) (c : Bit) : CMatrix (External k K) :=
  (1 : CMatrix (External k K)) - (upper a F c * (upper a F c)ᴴ + lower a F c * (lower a F c)ᴴ)

def complementBA (a : Tag K) (F : Frames k K) (c : Bit) : CMatrix (External k K) :=
  (1 : CMatrix (External k K)) - other a F c * (other a F c)ᴴ

theorem complementAB_upper (a : Tag K) (F : Frames k K) (c : Bit) :
    complementAB a F c * upper a F c = 0 := by
  simp [complementAB, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

theorem complementAB_lower (a : Tag K) (F : Frames k K) (c : Bit) :
    complementAB a F c * lower a F c = 0 := by
  simp [complementAB, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

theorem complementBA_other (a : Tag K) (F : Frames k K) (c : Bit) :
    complementBA a F c * other a F c = 0 := by
  simp [complementBA, Matrix.sub_mul, Matrix.mul_assoc]

theorem complementAB_bound (a : Tag K) (F : Frames k K) (c : Bit) :
    Bound 1 (complementAB a F c) := by
  apply Bound.projection
  · simp [complementAB]
  · conv => lhs; rhs; unfold complementAB
    rw [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      complementAB_upper, complementAB_lower]
    simp

theorem complementBA_bound (a : Tag K) (F : Frames k K) (c : Bit) :
    Bound 1 (complementBA a F c) := by
  apply Bound.projection
  · simp [complementBA]
  · conv => lhs; rhs; unfold complementBA
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, complementBA_other]
    simp

end QuantumSwitch.Accuracy.Optimal.Precision
