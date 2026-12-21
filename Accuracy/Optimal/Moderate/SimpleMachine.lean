import Accuracy.Optimal.Moderate.Truncated

/-! # Realizing the two tags as an input-independent fair coin -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k : ℕ} [NeZero k] {C : Protocol k n}
  {D : Fin n → Geometry k} {s t : Fin n} {c : Pattern n}

abbrev coin (k n : ℕ) : Machine k n where
  Config := Unit
  Memory _ := Unit
  finite _ := inferInstance
  eqDec _ := inferInstance
  start := ()
  initial := ()
  support _ := 1
  support_start := rfl
  Outcome _ _ _ := Bit
  outcomes _ _ _ := inferInstance
  next _ _ _ _ := ()
  op _ _ _ _ := bell 2 • (1 : CMatrix (Fin k × Unit))
  bounded _ := by
    rw [one_kronecker_one]
    intro v
    rw [one_mulVec,one_mul]
  complete _ _ _ := by
    rw [one_kronecker_one]
    have he : star (bell 2) = bell 2 := conj_bell 2
    simp only [Matrix.conjTranspose_smul,he,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,bell_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
  compatible _ _ _ _ := by rw [one_kronecker_one,Matrix.one_mul]

def coinEvent (e : Colour → Bool) : (coin k n).Event :=
  fun _ _ f a => e (a,f)

def coinMap (D : Fin n → Geometry k) (c : Pattern n) (x : Pairs n k) (s : Fin n) :=
  bell 2 • vacate (filterBranch (D s) (c s).2) (x s)

def coinPart (D : Fin n → Geometry k) (c : Pattern n) (x : Pairs n k)
    (l : List (Fin n)) : PrivateFactors k n :=
  fun s => if s ∈ l then coinMap D c x s else 1

theorem coinPart_cons {l : List (Fin n)} (hs : s ∉ l) (x : Pairs n k) (c : Pattern n) (D : Fin n → Geometry k) :
    coinPart D c x (s::l) =
      update (coinPart D c (update x s 0) l) s
        (coinMap D c x s * coinPart D c (update x s 0) l s) := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [coinPart,hs]
  · simp [coinPart,coinMap,ht]

theorem coin_read (D : Fin n → Geometry k) (c : Pattern n) (s : Fin n)
    (x : Pairs n k) (u : Batch C Unit) :
    entry (stageX s (bell 2 • (1 : CMatrix (Fin k × Unit))) (readSlot C s (D s) (c s).2 u)) x () =
      recordOp C (Fin k) s (coinMap D c x s) (entry u (update x s 0) ()) := by
  rw [stageX_matrix_smul,stageX_one]
  funext ⟨i,h,z⟩
  simp only [entry,readSlot,Pi.smul_apply,smul_eq_mul,coinMap]
  rw [recordOp_apply,recordOp_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]


end QuantumSwitch.Accuracy.Optimal.Moderate
