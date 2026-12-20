import QuantumSwitch.Stinespring.Port.Choi
import QIT.States.MaximallyEntangled

/-!
# Entanglement fidelity as a sum of Bell contractions

The maximally entangled projector is normalized. The Choi matrices use
the input-first, unnormalized convention. This accounts for the factor
1/d in front of the final sum of compressed traces.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell

noncomputable section

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def test (D : CMatrix (T × T)) : ℂ := ∑ x, ∑ y, D (x,x) (y,y)

omit [DecidableEq T] in
theorem test_transpose (D : CMatrix (T × T)) : test Dᵀ = test D := by
  rw [test, Finset.sum_comm]
  rfl

omit [DecidableEq T] in
theorem test_sum {I : Type} [Fintype I] (D : I → CMatrix (T × T)) :
    test (∑ i, D i) = ∑ i, test (D i) := by
  simp only [test, Matrix.sum_apply]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem J_mul {I : Type} (r : Fin n) (B : Matrix (Sender T n) I ℂ) (u : Rest T r) (i : I) :
    ((J T r)ᴴ * B) u i =
      ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) * ∑ x : T, B (x,fill r x u) i := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (pick T r).symm, Fintype.sum_prod_type]
  change (∑ y, ∑ w, star (J T r (x,fill r y w) u) * B (x,fill r y w) i) = _
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem mul_J {I : Type} (r : Fin n) (B : Matrix I (Sender T n) ℂ) (i : I) (u : Rest T r) :
    (B * J T r) i u =
      ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) * ∑ x : T, B i (x,fill r x u) := by
  have h := congrArg star (J_mul r Bᴴ u i)
  change ((J T r)ᴴ * Bᴴ)ᴴ i u = _ at h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  simpa [Matrix.conjTranspose_apply, mul_comm] using h

theorem compress_trace (r : Fin n) (B : CMatrix (Sender T n)) :
    ((J T r)ᴴ * B * J T r).trace = (Fintype.card T : ℂ)⁻¹ * test (reduce r B) := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ)⁻¹ * (Real.sqrt (Fintype.card T) : ℂ)⁻¹ =
      (Fintype.card T : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  simp only [Matrix.trace, Matrix.diag_apply, mul_J, J_mul, ← Finset.mul_sum,
    ← mul_assoc, hs, test, reduce, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Nonempty T]

def bell (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] : CMatrix (T × T) :=
  (State.maximallyEntangled (Equiv.refl T)).matrix

theorem bell_entry (x y a b : T) :
    bell T (x,a) (y,b) = if x = a ∧ y = b then (Fintype.card T : ℂ)⁻¹ else 0 := by
  have hs : (Real.sqrt (Fintype.card T) : ℂ) ^ 2 = (Fintype.card T : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  by_cases hx : x = a <;> by_cases hy : y = b <;>
    simp [bell, PureVector.maximallyEntangled_amp, hx, hy, ← sq, inv_pow, hs]

theorem bell_test (D : CMatrix (T × T)) :
    (bell T * D).trace = (Fintype.card T : ℂ)⁻¹ * test D := by
  rw [Matrix.trace_mul_comm, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, bell_entry,
    ite_and, mul_ite, mul_zero]
  simp [test, Finset.mul_sum, mul_comm]

/-- Entanglement fidelity of P on the maximally mixed input. -/
def fidelity (P : Channel T T) : ℂ :=
  (bell T * (((Channel.idChannel T).prod P).map (bell T))).trace

theorem normalized_choi (P : Channel T T) :
    ((Channel.idChannel T).prod P).map (bell T) =
      (Fintype.card T : ℂ)⁻¹ • MatrixMap.choi P.map := by
  have h : bell T = ∑ x, ∑ y, (Fintype.card T : ℂ)⁻¹ •
      Matrix.kronecker (Matrix.single x y 1) (Matrix.single x y 1) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    simp [bell_entry, Matrix.sum_apply, Matrix.kronecker, Matrix.single, ite_and,
      mul_ite, eq_comm]
  rw [h]
  simp only [map_sum, map_smul, prod_map, idChannel_map, LinearMap.id_apply]
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [Matrix.sum_apply, Matrix.kronecker, Matrix.single_apply, ite_and, mul_ite, ite_mul]
  rfl

theorem fidelity_contraction (M : POVM (Fin n) (Sender T n)) (C : CMatrix (Words n T))
    (h : (Cᴴ * C).trace = 1) :
    fidelity (Program.decode (retrieve M T) (resource C h).state) =
      (Fintype.card T : ℂ)⁻¹ * ∑ r, ((J T r)ᴴ * weighted C (M.effects r) * J T r).trace := by
  rw [fidelity, normalized_choi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, bell_test,
    choi_decode, test_transpose, test_sum, Finset.mul_sum _ _ _]
  simp_rw [compress_trace]

end

end QuantumSwitch.Port
