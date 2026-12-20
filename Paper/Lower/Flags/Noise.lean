import Paper.Lower.Flags.Linear
import Paper.Lower.Flags.Normalization
import QuantumSwitch.Channels.Mixture

/-!
# The replacement and noisy channels used by the physical experiment
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open scoped ComplexOrder MatrixOrder

variable {T : Register} {R : Type} [Fintype R]

def ofFamily (A : R → CMatrix T) (ha : innerStep A A = 1) : Channel T T where
  map := MatrixMap.ofKraus A
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
    (by simpa [MatrixMap.krausAdjoint,innerStep] using ha)
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

def clean (W : Matrix (T × R) T ℂ) (hw : Wᴴ * W = 1) : Channel T T :=
  ofFamily (block W) ((block_inner W).trans hw)

def blank (T : Register) [Nonempty T] : Channel T T :=
  ofFamily (replaced T) (replaced_iso T)

theorem blank_entry [Nonempty T] (X : CMatrix T) (y z : T) :
    (blank T).map X y z =
      if y = z then (Fintype.card T : ℂ)⁻¹ * X.trace else 0 := by
  change MatrixMap.ofKraus (replaced T) X y z = _
  have hh (e : T × T) : (replaced T e * X * (replaced T e)ᴴ) y z =
      if e.2 = y then if e.2 = z then β T ^ 2 * X e.1 e.1 else 0 else 0 := by
    rw [replaced_eq, Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
    rw [Matrix.conjTranspose_single,Matrix.single_mul_mul_single,Matrix.smul_apply,
      Matrix.smul_apply, Matrix.single_apply]
    by_cases hy : e.2 = y <;> by_cases hz : e.2 = z <;>
      simp [β,hy,hz,sq,mul_assoc]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk,AddHom.coe_mk, Matrix.sum_apply,hh,
    Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.mem_univ,ite_true,β_square]
  by_cases he : y = z <;> simp [he, Matrix.trace, Finset.mul_sum]

theorem blank_map [Nonempty T] (X : CMatrix T) :
    (blank T).map X = ((Fintype.card T : ℂ)⁻¹ * X.trace) • 1 := by
  ext i j
  rw [blank_entry]
  simp [Matrix.one_apply,mul_ite]

def blend (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (D A : Channel T T) : Channel T T where
  map := mixMap η D.map A.map
  completelyPositive := by
    have h : MatrixMap.choi (mixMap η D.map A.map) =
      (η : ℂ) • MatrixMap.choi D.map + ((1-η : ℝ) : ℂ) • MatrixMap.choi A.map := by
      ext i j; rfl
    rw [MatrixMap.IsCompletelyPositive,h]
    exact (Matrix.PosSemidef.smul D.completelyPositive (show (0 : ℂ) ≤ η by exact_mod_cast h₀)).add
      (Matrix.PosSemidef.smul A.completelyPositive (show (0 : ℂ) ≤ ((1-η : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr h₁))
  mapsPositive X hx := by
    exact ((D.mapsPositive X hx).smul (show (0 : ℂ) ≤ η by exact_mod_cast h₀)).add
      ((A.mapsPositive X hx).smul (show (0 : ℂ) ≤ ((1-η : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr h₁))
  tracePreserving := by
    intro X
    rw [mixMap,LinearMap.add_apply, LinearMap.smul_apply,LinearMap.smul_apply,
      Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,D.tracePreserving,A.tracePreserving]
    push_cast
    simp only [smul_eq_mul]
    ring

variable [Nonempty T]

def mixed (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (W : Matrix (T × R) T ℂ) (hw : Wᴴ * W = 1) : Channel T T :=
  blend η h₀ h₁ (blank T) (clean W hw)

theorem mixed_map (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (W : Matrix (T × R) T ℂ) (hw : Wᴴ * W = 1) :
    (mixed η h₀ h₁ W hw).map =
      mixMap η (MatrixMap.ofKraus (replaced T)) (MatrixMap.ofKraus (block W)) := rfl

theorem mixture (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (W : Matrix (T × R) T ℂ) (hw : Wᴴ * W = 1) :
    Mixture (1-η) (mixed η h₀ h₁ W hw) (clean W hw) (blank T) := by
  intro X
  rw [sub_sub_cancel,add_comm]
  rfl

end

end QuantumSwitch.Paper.Lower.Flags
