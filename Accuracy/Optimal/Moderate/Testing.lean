import Accuracy.Optimal.Moderate.Pending

/-!
# Comparing a coherent endpoint with the two test outcomes

The two outcomes may be kept as separate classical flags. The squared
norm inequality for their sum costs two, and the fair coin costs two
more. No coherence is required between recorded flags.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

theorem three_add (t s : Fin n) (u v : Batch C A) :
    three C t s (u+v) = three C t s u + three C t s v := by
  simp only [three,triple,map_add]

theorem three_smul (t s : Fin n) (c : ℂ) (u : Batch C A) :
    three C t s (c • u) = c • three C t s u := by
  simp only [three,triple,map_smul]

variable [Fintype A]

theorem stageX_matrix_add (i : Fin n) (P Q : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Batch C A) :
    stageX i (P+Q) u = stageX i P u + stageX i Q u := by
  funext p
  simp [stageX,add_mul,Finset.sum_add_distrib]

theorem stageX_matrix_smul (i : Fin n) (c : ℂ) (P : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Batch C A) : stageX i (c • P) u = c • stageX i P u := by
  funext p
  simp [stageX,Finset.mul_sum,mul_assoc]

theorem two_tests (t s i : Fin n) (u : Batch C A) {P Q R : CMatrix (Fin k × A)}
    (he : P + Q = (Real.sqrt (1/2) : ℂ) • R) (hu : stageX i R u = u) :
    weight (three C t s u) ≤ 4 * (weight (three C t s (stageX i P u)) +
      weight (three C t s (stageX i Q u))) := by
  have h := weight_add_le (three C t s (stageX i P u)) (three C t s (stageX i Q u))
  rw [← three_add,← stageX_matrix_add,he,stageX_matrix_smul,hu,three_smul,weight_scale,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)] at h
  linarith only [h]

namespace Machine

variable {M : Machine k n} {z : M.Config}

abbrev Pick (M : Machine k n) := Bit → M.Event

def Tests (M : Machine k n) (pick : M.Pick) : Prop :=
  ∀ z i d, ∀ (C : Protocol k n) (t s : Fin n) (u : Batch C (M.Memory z)),
    stageX i ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) u = u →
    weight (three C t s u) ≤ 4 * ∑ r : M.Outcome z i (true,.inl d),
      if pick d z i (true,.inl d) r then
        weight (three C t s (stageX i (M.op z i (true,.inl d) r) u)) else 0

variable [NeZero k]

def charged (D : Fin n → Geometry k) (m : ℕ) (t s : Fin n) (u : Batch C A) :=
  weight (three C t s (prepare D m t s u))

theorem charged_unmarked (D : Fin n → Geometry k) (ht : t ≠ i) (hs : s ≠ i)
    {u : Batch C (M.Memory z)} (hu : Vacant i u)
    (hr : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) u = u) :
    charged D i.val t s u = ∑ f, ∑ r : M.Outcome z i f,
      charged D (i.val+1) t s (result C (D i) u ⟨f,r⟩) := by
  let w := three C t s (prepare D i.val t s u)
  have hv : Vacant i w := (hu.prepare ht hs D _).three ht hs
  have hw : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) w = w := by
    unfold w
    rw [← three_stage ht hs,prepare_memory,hr]
  change weight w = _
  rw [← hv.readMass,← readSlot_sum i (D i)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [result,charged,prepare_stage D (Nat.lt_succ_self _),prepare_comm D ht hs,
    three_stage ht hs,three_read ht hs]
  symm
  exact stageX_complete i (M.op z i f) (readSlot C i (D i) f w)
    (by rw [M.complete,readSlot_memory i,hw])

theorem charged_test (D : Fin n → Geometry k) {pick : M.Pick} (hp : M.Tests pick)
    {u : Batch C (M.Memory z)}
    (hr : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) u = u)
    (d : Bit) (he : prepare D (i.val+1) t s (readSlot C i (D i) (true,.inl d) u) =
      prepare D i.val t s u) :
    charged D i.val t s u ≤ 4 * ∑ r : M.Outcome z i (true,.inl d),
      if pick d z i (true,.inl d) r then charged D (i.val+1) t s
        (result C (D i) u ⟨(true,.inl d),r⟩) else 0 := by
  simp only [result,charged,prepare_stage D (Nat.lt_succ_self _),he]
  exact hp z i d C t s (prepare D i.val t s u) (by rw [prepare_memory,hr])

end Machine


end QuantumSwitch.Accuracy.Optimal.Moderate
