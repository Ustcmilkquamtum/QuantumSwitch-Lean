import Accuracy.Optimal.Precision.FullRows

/-!
# Time-ordered forms of the endpoint and differential operators
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Capture

def visibleLift (k K : ℕ) (X : Type) :
    CMatrix (Hidden k X) →ₗ[ℂ] CMatrix (WireOut k K × Hidden k X) where
  toFun A := (1 : CMatrix (WireOut k K)) ⊗ₖ A
  map_add' A B := Matrix.kronecker_add _ _ _
  map_smul' z A := by rw [Matrix.kronecker_smul]; rfl

theorem latent_apply {X : Type} [Fintype X] (M : CMatrix (Hidden k X))
    (f : Target.Output k K (Hidden k X)) (w : World k K) :
    Target.latent M f w = visibleLift k K X M *ᵥ f w := rfl

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev full := visibleLift k K (S.privateSpace C a)

theorem full_one :
    S.full C a ((S.paid C a c e).one s l) = S.rowA C a c e s l := by
  rw [Marks.one,map_smul,map_sum]
  rfl

theorem full_two :
    S.full C a ((S.paid C a c e).two s l) = S.rowB C a c e s l := by
  rw [Marks.two,map_smul,map_sum]
  rfl

theorem full_single :
    S.full C a ((S.paid C a c e).single l) =
      (k:ℂ)⁻¹ • ∑ s, S.rowA C a c e s l := by
  rw [Marks.single,map_smul,map_sum]
  simp only [full_one]

def orderTerm (t : Fin q) :=
  S.atomB C a c e t l m * S.rowA C a c e s l

def reverseTerm (t : Fin q) :=
  S.rowB C a c e t l * S.atomA C a c e s l m

theorem full_ordered :
    S.full C a ((S.paid C a c e).ordered m) =
      ((k:ℂ)⁻¹)^2 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, S.orderTerm C a c e s l m t := by
  simp only [Marks.ordered,map_smul,map_sum,orderTerm,← rowA_commute]
  simp only [rowA,
    Matrix.smul_mul,Matrix.sum_mul,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun g _ => ?_
  rw [pow_succ,atomB,markA,markB,attach_mul,Matrix.mul_one]
  rfl

theorem full_reverse :
    S.full C a ((S.paid C a c e).reverse m) =
      ((k:ℂ)⁻¹)^2 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, S.reverseTerm C a c e s l m t := by
  simp only [Marks.reverse,map_smul,map_sum,reverseTerm,← rowB_commute]
  simp only [rowB,
    Matrix.mul_smul,Matrix.mul_sum,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun g _ => ?_
  rw [pow_succ,atomA,markA,markB,attach_mul,Matrix.one_mul]
  rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
