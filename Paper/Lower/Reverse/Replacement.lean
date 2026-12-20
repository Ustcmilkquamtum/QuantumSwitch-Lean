import Accuracy.Lower.Frame.LocalGram

/-!
# A replacement preserves the slot input and sends one half of a fresh Bell pair
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {T : Register}

/-- A free output, with a linear map C applied to the stored input. -/
def emit (C : CMatrix T) (e : T × T) : CMatrix T :=
  of fun y x => if y = e.2 then C e.1 x else 0

def replaced (T : Register) : T × T → CMatrix T :=
  emit ((Real.sqrt (Fintype.card T) : ℂ)⁻¹ • 1)

theorem replaced_eq (T : Register) (e : T × T) :
    replaced T e = (Real.sqrt (Fintype.card T) : ℂ)⁻¹ • single e.2 e.1 1 := by
  ext y x
  by_cases h : y = e.2 <;> by_cases k : e.1 = x <;>
    simp [replaced, emit, h, k, one_apply]
  grind

theorem emit_inner (C D : CMatrix T) :
    innerStep (emit C) (emit D) = (Fintype.card T : ℂ) • (Cᴴ * D) := by
  ext x y
  simp [innerStep, Matrix.sum_apply, Fintype.sum_prod_type, emit, mul_apply,
    ← Finset.mul_sum, nsmul_eq_mul]

theorem replaced_iso (T : Register) [Nonempty T] :
    innerStep (replaced T) (replaced T) = 1 := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = Fintype.card T := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [replaced, emit_inner]
  simp only [Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  rw [← sq, inv_pow, hs, mul_inv_cancel₀ hd, one_smul]

def storeCell (a b : T) (A : T × T → CMatrix T) (e : T × T) : CMatrix T :=
  if e.1 = a then A (b,e.2) else 0

def halfCell (a b : T) (A : T × T → CMatrix T) (e : T × T) : CMatrix T :=
  if e.2 = a then A (e.1,b) else 0

theorem storeCell_emit (a b : T) (C : CMatrix T) :
    storeCell a b (emit C) =
      emit (of fun i j => if i = a then C b j else 0 : CMatrix T) := by
  funext e
  ext y x
  by_cases h : e.1 = a <;> simp [storeCell, emit, h]

theorem halfCell_inner (a b : T) (C D : CMatrix T) :
    innerStep (emit C) (halfCell a b (emit D)) =
      (if a = b then (Fintype.card T : ℂ)⁻¹ else 0) • innerStep (emit C) (emit D) := by
  have : Nonempty T := ⟨a⟩
  have hd : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [emit_inner, smul_smul]
  simp only [innerStep, Fintype.sum_prod_type, halfCell, mul_ite, Matrix.mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext x y
  by_cases h : a = b <;>
    simp [Matrix.sum_apply, emit, mul_apply, h, hd, eq_comm (a := b)]

variable {n : ℕ}

/-- The suffix strictly after p is fixed. The slot p has a free output
and the action on Xₚ may depend on the summand in a superposition. -/
def released (b : Base T (T × T) n) (p : Fin n) (A : Family T (T × T) n) : Prop :=
  b.before (p.val+1) A ∧ ∃ C : CMatrix T, A p = emit C

theorem released_of_before {b : Base T (T × T) n} {p : Fin n}
    (hp : b.family p = replaced T) {A : Family T (T × T) n} (h : b.before p.val A) :
    released b p A :=
  ⟨fun j hj => h j (le_trans (Nat.le_succ _) hj), _, (h p le_rfl).trans hp⟩

end

end QuantumSwitch.Paper.Lower.Reverse
