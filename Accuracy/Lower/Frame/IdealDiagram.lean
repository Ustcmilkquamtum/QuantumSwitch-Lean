import Accuracy.Lower.Frame.Diagram
import Accuracy.Lower.Frame.BellChain

/-!
# The ideal mixed response

Each term in the compressed ideal chain is the product of a single
entry from each metric. Its mixed derivative leaves one trace of each
exposed projection and the number of active middle coordinates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {E : Type} [Fintype E]

def rho (K : E → CMatrix (Visible k)) (V : Basis k) (i j : Pair k) : ℂ :=
  ∑ e, conj (readPair K 0 V 0 e (i.1,j.1)) * readPair K 0 V 1 e (i.2,j.2)

abbrev IdealIndex (k : ℕ) := Pair k × Pair k × Pair k

def chainDiagram (k : ℕ) : Diagram k (IdealIndex k) where
  first e := Word.entry e.1 e.2.1
  second e := Word.entry e.1 e.2.2

def chainArray (k : ℕ) : Array2 k (IdealIndex k) :=
  fun e i j => if i = e.2.1 ∧ j = e.2.2 then ((k : ℂ)⁻¹)^3 else 0

theorem chain_read (Z W : CMatrix (Pair k)) (i j : Pair k) :
    (chainDiagram k).read Z W i j (chainArray k) =
      ((k : ℂ)⁻¹)^3 * ∑ p : Pair k, Z p i * W p j := by
  change (∑ e : IdealIndex k, chainArray k e i j *
      ((Word.entry e.1 e.2.1).value Z * (Word.entry e.1 e.2.2).value W)) = _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  simp [chainArray,ite_and,ite_mul]

theorem rho_ideal (A B : Location k n) (i j : Pair k) :
    rho (Location.ideal A B) B.V i j =
      (chainDiagram k).read A.G.Z B.G.Z i j (chainArray k) := by
  rw [rho,chain_read]
  simp only [Location.ideal_zero]
  exact chain_cross A.G B.G (i.1,j.1) (i.2,j.2)

def leading (k : ℕ) (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :=
  ((k : ℂ)⁻¹)^6 * I.card * P.trace * D.trace

theorem chain_response (I : Finset (Pair k)) (Z W P D : CMatrix (Pair k)) :
    (chainDiagram k).response I Z W P D (chainArray k) = leading k I P D := by
  rw [Diagram.response_direction]
  have he (p : Pair k) :
      (∑ e : IdealIndex k, ∑ i, ∑ j, chainArray k e i j *
        ((Word.entry e.1 e.2.1).direction Z P p i *
          (Word.entry e.1 e.2.2).direction W D p j)) =
      ((k : ℂ)⁻¹)^3 * P.trace * D.trace := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · rw [Fintype.sum_prod_type]
      simp [chainArray,ite_and,ite_mul,Matrix.trace,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    · intro u _ hu
      simp [Ne.symm hu]
  simp only [chainDiagram,he, Finset.sum_const,nsmul_eq_mul,leading]
  ring

end QuantumSwitch.Accuracy.Lower.Frame
