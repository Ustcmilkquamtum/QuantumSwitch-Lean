import Accuracy.Optimal.Shared.BPrice.Pull
import Accuracy.Optimal.Shared.BPrice.Record
import Accuracy.Optimal.Shared.BPrice.Joint
import Accuracy.Optimal.Shared.BPrice.Stage

/-! # A fixed test at one B site in terms of the two input stages -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

variable (Q X Y : CMatrix (Fin k)) (e : Bit)

def stages (K : ℕ) :=
  (tariff k : ℂ) • ((2 * X.trace) • inject K 0 e (Q * Y * Q) +
    (Q*Y*Q).trace • inject K 1 e X)

theorem filter_apply (D : Box k K) :
    screenRecord (filtered Q e X Y) D =
      (3:ℂ)⁻¹ • screenRecord (move e e (X ⊗ₖ (Q*Y*Q))) D := by
  have ht : effective (K:=K) (filtered Q e X Y) =
      (3:ℂ)⁻¹ • effective (move e e (X ⊗ₖ (Q*Y*Q))) := by
    ext ⟨r,i⟩ ⟨t,j⟩
    cases i <;> cases j <;> by_cases h : r = t <;> simp [effective,filtered,h]
  funext a
  simp only [screenRecord,LinearMap.coe_mk,AddHom.coe_mk,changeRecord,ht,
    Matrix.smul_apply,smul_eq_mul,Pi.smul_apply,Finset.smul_sum,smul_smul]

theorem filtered_mixed [NeZero k] [NeZero K] (F : Frames k K) :
    mixed (boxB F) (screenRecord (filtered Q e X Y) (boxB F)) =
      resetLaw (stages Q X Y e K) := by
  rw [filter_apply,map_smul,show boxB F = install (coreB F) 1 from rfl,
    screen_install]
  change (3:ℂ)⁻¹ • mixed (boxB F) (install (Precision.alter _ _) 1) = _
  rw [mixed_B,unfiltered,← map_smul]
  congr 1
  simp only [stages,smul_add,smul_smul,inject,LinearMap.coe_mk,AddHom.coe_mk]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    simp [tariff]
    ring
  · congr 1
    simp [tariff]
    ring

theorem tensor_sum {I A B : Type} [Fintype I] (T : CMatrix A) (f : I → CMatrix B) :
    T ⊗ₖ (∑ i, f i) = ∑ i, T ⊗ₖ f i := by
  ext x y
  simp [Matrix.sum_apply,Finset.mul_sum]

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

def sector :=
  (((S.staged C a).deck.gate s).relay (resetLaw (stages (S.activeY C a s n) X Y e K))) ⊗ₖ
    Matrix.single n n (1:ℂ)

theorem branches :
    response S C a s (boxB F) (boxB F) (stripCell e e X Y) = ∑ n, sector X Y e S C a s n := by
  ext ⟨x,m⟩ ⟨y,j⟩
  erw [record_response,filtered_mixed,Matrix.sum_apply,
    Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp [sector,Matrix.single_apply,mul_ite]
  · intro n _ hn
    simp [sector,hn]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
