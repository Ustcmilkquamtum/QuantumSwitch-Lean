import Accuracy.Lower.Frame.Packed
import Accuracy.Lower.Frame.BellChain

/-!
# Control coherence and population tests

The diagonal test detects occupation of the required output frame.
The coherence test pairs control zero with control one after exchange.
For the ideal switch its value is the total weight of the Bell chain.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {E : Type} [Fintype E] {C : Protocol k n}

def population (K : E → CMatrix (Visible k)) (b : Bit) (V : Basis k) (c : Bit) :=
  ∑ e, weight (readPair K b V c e)

def coherence (K : E → CMatrix (Visible k)) (U V : Basis k) (c : Bit) :=
  ∑ e, overlap (readPair K 0 V c e) (fun p => readPair K 1 U c e p.swap)

theorem population_test (K : E → CMatrix (Visible k)) (b : Bit) (V : Basis k) (c : Bit) :
    (test K (probe k b c) (probe k b c) ((detector b V c)ᴴ * detector b V c)).re =
      population K b V c := by
  rw [test_weight, Complex.ofReal_re]
  rfl

theorem coherence_test (K : E → CMatrix (Visible k)) (U V : Basis k) (c : Bit) :
    test K (probe k 0 c) (probe k 1 c) ((detector 0 V c)ᴴ * reverseDetector 1 U c) =
      coherence K U V c := by
  simp only [test, ← Matrix.mulVec_mulVec, adjoint_pair (detector 0 V c)ᴴ,
    Matrix.conjTranspose_conjTranspose]
  rfl

theorem weight_sub_re {X : Type} [Fintype X] (u v : X → ℂ) :
    weight (u-v) = weight u + weight v - 2 * (overlap u v).re := by
  have he := congrArg Complex.re (overlap_self (u-v)).symm
  rw [overlap_sub_left, overlap_sub_right, overlap_sub_right, overlap_self,
    overlap_self, overlap_flip u v] at he
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.conj_re] at he
  linarith only [he]

namespace Location

variable {A B : Location k n}

theorem family_swap (hAB : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) : A.family B = B.family A := by
  funext t
  have ht := Finset.mem_union.mp (hu.symm ▸ Finset.mem_univ t : t ∈ A.slots ∪ B.slots)
  rcases ht with h | h
  · have hj := Finset.disjoint_left.mp hAB h
    simp [family,h,hj]
  · have hj := Finset.disjoint_left.mp hAB.symm h
    simp [family,h,hj]

theorem population_physical (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    population (physicalKraus C (B.family A)) b B.V c = weight (reduced C B A b c) := by
  rw [reduced_packed, packed_weight]
  rfl

theorem coherence_physical (C : Protocol k n) (c : Bit) (he : A.family B = B.family A) :
    coherence (physicalKraus C (B.family A)) A.V B.V c =
      overlap (reduced C B A 0 c) (exchange C (reduced C A B 1 c)) := by
  rw [reduced_packed, reduced_packed, he, packed_exchange, packed_pair]
  rfl

variable [NeZero k]

theorem population_zero (A B : Location k n) (c : Bit) :
    population (ideal A B) 0 B.V c = 1 := by
  have he (e : Private k × Private k) :
      readPair (ideal A B) 0 B.V c e = fun p => bellChain A.G B.G c p e :=
    funext (ideal_zero A B c e)
  simp only [population,he,chain_weight]

theorem population_one (A B : Location k n) (c : Bit) :
    population (ideal A B) 1 A.V c = 1 := by
  have he (e : Private k × Private k) :
      weight (readPair (ideal A B) 1 A.V c e) = weight (fun p => bellChain A.G B.G c p e) := by
    rw [show readPair (ideal A B) 1 A.V c e = (fun p => bellChain A.G B.G c p.swap e) from
      funext (ideal_one A B c e)]
    exact weight_swap (fun p => bellChain A.G B.G c p e)
  simp only [population,he,chain_weight]

theorem coherence_ideal (A B : Location k n) (c : Bit) :
    coherence (ideal A B) A.V B.V c = 1 := by
  have he (e : Private k × Private k) :
      (fun p => readPair (ideal A B) 1 A.V c e p.swap) = readPair (ideal A B) 0 B.V c e := by
    funext p
    rw [ideal_one,ideal_zero]
    rfl
  simp only [coherence,he,overlap_self, ← Complex.ofReal_sum]
  change (population (ideal A B) 0 B.V c : ℂ) = 1
  rw [population_zero, Complex.ofReal_one]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
