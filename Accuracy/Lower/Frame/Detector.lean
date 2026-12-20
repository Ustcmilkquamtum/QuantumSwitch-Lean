import Accuracy.Lower.Frame.Polarization
import Accuracy.Lower.Frame.Visible

/-!
# Bell probes and decoding the visible return

The reduced pair is indexed by the input reference followed by the
logical output. The decoder is a contraction even on outputs with
the wrong stage, control or colour.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k : ℕ} {E : Type}

abbrev Branch (k : ℕ) := Visible k × Fin k

def probe (k : ℕ) (b c : Bit) : Branch k → ℂ :=
  fun p => if p.1 = (b,0,c,p.2) then bell k else 0

theorem probe_weight [NeZero k] (b c : Bit) : weight (probe k b c) = 1 := by
  rw [weight_prod_right]
  simp [weight, probe, apply_ite (‖·‖), ite_pow, bell_norm_sq, NeZero.ne k]

theorem probe_orthogonal {b c d e : Bit} (hne : (b,c) ≠ (d,e)) :
    overlap (probe k b c) (probe k d e) = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨x,i⟩ _
  have h : (b,(0 : Fin 3),c,i) ≠ (d,0,e,i) := by
    simpa using hne
  by_cases hx : x = (b,0,c,i)
  · subst x
    simp [probe, h]
  · simp [probe, hx]

theorem run_probe (K : E → CMatrix (Visible k)) (b c : Bit) (e : E)
    (y : Visible k) (i : Fin k) :
    runVec K (probe k b c) e (y,i) = bell k * K e y (b,0,c,i) := by
  rw [runVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, ite_mul,
    mul_one, zero_mul]
  simp [probe, mul_comm]

def detector (b : Bit) (V : Basis k) (c : Bit) : Matrix (Pair k) (Branch k) ℂ :=
  Matrix.of fun p x => if p.1 = x.2 then conj (physical b V c p.2 x.1) else 0

theorem detector_apply (b : Bit) (V : Basis k) (c : Bit) (v : Branch k → ℂ)
    (i j : Fin k) :
    (detector b V c *ᵥ v) (i,j) = ∑ y, conj (physical b V c j y) * v (y,i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [detector, ite_mul]

theorem detector_bound (b : Bit) (V : Basis k) (c : Bit) : Bound 1 (detector b V c) := by
  intro v
  have he (i : Fin k) (y : Visible k) :
      ((Q b V c)ᴴ *ᵥ (fun x => v (x,i))) y =
        if y = slot y.2.2.2 then (detector b V c *ᵥ v) (i,y.2.2.2) else 0 := by
    rw [detector_apply, Matrix.mulVec, dotProduct]
    by_cases hy : y = slot y.2.2.2
    · simp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_left hy]
      rfl
    · simp [Q, hy]
  have hw (i : Fin k) :
      weight (fun j => (detector b V c *ᵥ v) (i,j)) =
        weight ((Q b V c)ᴴ *ᵥ (fun x => v (x,i))) := by
    simp [weight, Fintype.sum_prod_type, he, slot, ite_and, apply_ite (‖·‖), ite_pow]
  rw [weight_prod, weight_prod_right v, Finset.mul_sum]
  simp_rw [hw]
  exact Finset.sum_le_sum fun i _ => Q_adjoint_bound b V c _

def reverseDetector (b : Bit) (V : Basis k) (c : Bit) : Matrix (Pair k) (Branch k) ℂ :=
  Matrix.of fun p x => detector b V c p.swap x

theorem reverseDetector_apply (b : Bit) (V : Basis k) (c : Bit) (v : Branch k → ℂ)
    (p : Pair k) :
    (reverseDetector b V c *ᵥ v) p = (detector b V c *ᵥ v) p.swap := rfl

theorem reverseDetector_bound (b : Bit) (V : Basis k) (c : Bit) :
    Bound 1 (reverseDetector b V c) :=
  (detector_bound b V c).permute (Equiv.refl _) (Equiv.prodComm _ _)

def readPair (K : E → CMatrix (Visible k)) (b : Bit) (V : Basis k) (c : Bit) (e : E) :=
  detector b V c *ᵥ runVec K (probe k b c) e

theorem readPair_apply (K : E → CMatrix (Visible k)) (b : Bit) (V : Basis k) (c : Bit)
    (e : E) (i j : Fin k) :
    readPair K b V c e (i,j) =
      ∑ y, conj (physical b V c j y) * (bell k * K e y (b,0,c,i)) := by
  rw [readPair, detector_apply]
  simp only [run_probe]

end QuantumSwitch.Accuracy.Lower.Frame
