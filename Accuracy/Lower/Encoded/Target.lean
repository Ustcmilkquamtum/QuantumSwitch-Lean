import Accuracy.Lower.Rare.Gate
import QuantumSwitch.Channels.Words
import QuantumSwitch.Stinespring.Port.Depolarization
import QuantumSwitch.Stinespring.ProgramProduct

/-!
# The conditional active switch on the full enabled sector

All inactive sectors are left coherent. The successful Kraus operators
have support on the full enabled sector and flip both announcement bits.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker ComplexConjugate

variable {k : ℕ}

abbrev Programs (k m : ℕ) := Words m (Fin k × Fin k) × Words m (Fin k × Fin k)

def pairChoi [NeZero k] (m : ℕ) (A B : Channel (Fin k) (Fin k)) : State (Programs k m) :=
  (Words.productState (Port.choiState A) m).prod (Words.productState (Port.choiState B) m)

def regroup (k : ℕ) : View k ≃ Label × Bit × Fin k where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def wr (J : Mask) (u : Mask → ℝ) : CMatrix Label :=
  Matrix.of fun y x => if y = flips J x then (u x.1 : ℂ) else 0

def dress (J : Mask) (u : Mask → ℝ) (M : CMatrix (Bit × Fin k)) : CMatrix (View k) :=
  (wr J u ⊗ₖ M).submatrix (regroup k) (regroup k)

theorem dress_apply (J : Mask) (u : Mask → ℝ) (M : CMatrix (Bit × Fin k)) (x y : View k) :
    dress J u M y x = (if y.2.1 = flips J x.2.1 then (u x.2.1.1 : ℂ) else 0) *
      M (y.1,y.2.2) (x.1,x.2.2) := rfl

theorem wr_effect (J : Mask) (u : Mask → ℝ) (x y : Label) :
    ((wr J u)ᴴ * wr J u) x y = if x = y then ((u x.1 ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (flips J x)]
  · by_cases h : x = y
    · subst y
      simp [wr,sq]
    · simp [wr,h,(flips_injective J).ne h]
  · intro z _ hz
    simp [wr,hz]
  · simp

theorem dress_effect {I : Type} [Fintype I] (J : Mask) (u : Mask → ℝ)
    (M : I → CMatrix (Bit × Fin k)) (hM : ∑ i, (M i)ᴴ * M i = 1) :
    ∑ i, (dress J u (M i))ᴴ * dress J u (M i) =
      diagonal (fun x : View k => ((u x.2.1.1 ^ 2 : ℝ) : ℂ)) := by
  ext ⟨b,L,i⟩ ⟨c,T,j⟩
  simp only [dress,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.sum_apply,
    Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  rw [← Finset.mul_sum,← Matrix.sum_apply,hM]
  by_cases hl : L = T <;> by_cases hb : b = c <;> by_cases hi : i = j <;>
    simp [regroup,wr_effect,Matrix.one_apply,hl,hb,hi]

def fail (τ : Probability) : CMatrix (View k) :=
  diagonal fun x => if x.2.1.1 = both then (τ.a : ℂ) else 1

def success (τ : Probability) (A B : CMatrix (Fin k)) : CMatrix (View k) :=
  dress both (fun S => if S = both then τ.root else 0) (switchOp A B)

abbrev ActiveIndex (k : ℕ) := (Fin k × Fin k) × Fin k × Fin k

def targetOps (τ : Probability) (A B : Channel (Fin k) (Fin k)) :
    Unit ⊕ ActiveIndex k → CMatrix (View k) :=
  Sum.elim (fun _ => fail τ) (fun p => success τ (A.kraus p.1) (B.kraus p.2))

theorem switch_effect (A B : Channel (Fin k) (Fin k)) :
    ∑ p : ActiveIndex k, (switchOp (A.kraus p.1) (B.kraus p.2))ᴴ *
      switchOp (A.kraus p.1) (B.kraus p.2) = 1 := by
  have h := (qSwitch A B).tracePreserving
  rw [qSwitch_map_eq_ofKraus A B A.map_eq_ofKraus B.map_eq_ofKraus] at h
  simpa only [MatrixMap.krausAdjoint,Matrix.mul_one] using
    MatrixMap.krausAdjoint_one_of_tracePreserving _ h

theorem target_effect (τ : Probability) (A B : Channel (Fin k) (Fin k)) :
    ∑ i, (targetOps τ A B i)ᴴ * targetOps τ A B i = 1 := by
  simp only [targetOps,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    success,dress_effect _ _ _ (switch_effect A B)]
  rw [fail,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hS : x.2.1.1 = both
    · simp [hS,← sq,← Complex.ofReal_pow,τ.a_sq,τ.root_sq]
    · simp [hS]
  · simp [h]

def target (τ : Probability) (A B : Channel (Fin k) (Fin k)) : Channel (View k) (View k) where
  map := MatrixMap.ofKraus (targetOps τ A B)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using target_effect τ A B
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
