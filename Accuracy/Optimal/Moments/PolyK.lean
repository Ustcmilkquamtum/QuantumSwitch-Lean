import Accuracy.Optimal.Moments.Expansion
import Accuracy.Optimal.Moments.Instances
import Accuracy.Optimal.Shared.CollectiveFirst

/-! # Polynomial observables of a Gaussian Gram matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {T I J U : Type} [Fintype T] [DecidableEq T] {f g : CMatrix T → ℂ}

namespace Algebraic

theorem word_induction {P : (CMatrix T → ℂ) → Prop}
    (hw : ∀ (n : ℕ) (v w : Words n T), P (fun A => power n A v w))
    (hs : ∀ z : ℂ, ∀ f, P f → P (fun A => f A * z))
    (ha : ∀ {E : Type} [Fintype E] (f : E → CMatrix T → ℂ),
      (∀ i, P (f i)) → P (fun A => ∑ i, f i A)) (hf : Algebraic f) : P f := by
  obtain ⟨L,a,M,h⟩ := realize (fun A (_ : Unit) => f A) (fun _ => hf)
  have he : f = fun A => ∑ i : L.Space T, power (L.degree i.1) A (a i.1) i.2 * M i () := by
    funext A
    exact congrFun (h A) ()
  rw [he]
  exact ha _ (fun i => hs _ _ (hw _ _ _))

theorem gram_int (hf : Algebraic f) :
    Integrable (fun x => f (collectiveK x)) (standard (T × T)) := by
  refine word_induction (P := fun f => Integrable
    (fun x => f (collectiveK x)) (standard (T × T))) ?_ ?_ ?_ hf
  · exact fun n v w => rawGram_int n v w
  · exact fun _ _ h => h.mul_const _
  · exact fun g h => integrable_finsetSum _ (fun i _ => h i)

omit [Fintype T] [DecidableEq T] in
theorem prod (s : Finset I) {f : I → CMatrix T → ℂ}
    (h : ∀ i, Algebraic (f i)) : Algebraic (fun A => ∏ i ∈ s, f i A) := by
  choose p hp using h
  exact ⟨∏ i ∈ s, p i, fun A => by rw [map_prod]; simp only [hp]⟩

omit [Fintype T] [DecidableEq T] in
theorem power_entry {n : ℕ} (u v : Words n T) :
    Algebraic (fun A => power n A u v) :=
  prod Finset.univ (fun i => entry (u i) (v i))

end Algebraic

def flowAt (i j : T) (K : CMatrix T) (z : ℂ) :=
  K * (1 + z • Matrix.single i j 1)

@[simp] theorem flowAt_zero (i j : T) (K : CMatrix T) : flowAt i j K 0 = K := by simp [flowAt]

def GramDiff (i j : T) (f g : CMatrix T → ℂ) : Prop :=
  ∀ K, HasDerivAt (fun z => f (flowAt i j K z)) (g K) 0

theorem diff_power (i j : T) {n : ℕ} (u v : Words n T) :
    GramDiff i j (fun K => power n K u v) (fun K =>
      (power n K * collectiveOp n (Matrix.single i j 1)) u v) := by
  intro K
  simp only [flowAt,← power_mul]
  exact (Tangent.tensorPower n (Matrix.single i j 1)).left (power n K) u v

end QuantumSwitch.Accuracy.Optimal.Moments
