import Accuracy.Lower.Frame.HaarUpper
import Accuracy.Lower.Frame.Detector

/-!
# Moving from visible Bell tests to the compressed trajectory

Every history labels a Kraus matrix. The same compressed amplitudes
can be stored in the full trajectory space using a fixed coordinate
embedding of the returned register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {C : Protocol k n}

abbrev History (C : Protocol k n) := (Fin n → Private k) × C.env

def physicalKraus (C : Protocol k n) (F : Fills k n) (e : History C) : CMatrix (Visible k) :=
  lines C F e.1 e.2

theorem physical_map (C : Protocol k n) (F : Fills k n) :
    C.run (fun j => MatrixMap.ofKraus (F j)) = MatrixMap.ofKraus (physicalKraus C F) :=
  C.ofKraus_run F

def packed (C : Protocol k n) (f : History C → Pair k → ℂ) : State C :=
  fun z =>
    if z.2.2.2 = slot z.2.2.2.2.2.2 then
      f (z.2.1,z.2.2.1) (z.1,z.2.2.2.2.2.2) else 0

@[simp] theorem packed_slot (f : History C → Pair k → ℂ) (e : History C) (p : Pair k) :
    packed C f (p.1,e.1,e.2,slot p.2) = f e p := by
  simp [packed,slot]

theorem packed_exchange (f : History C → Pair k → ℂ) :
    exchange C (packed C f) = packed C (fun e p => f e p.swap) := by
  funext ⟨r,h,a,b,t,c,i⟩
  rw [exchange_apply]
  simp [packed,slot]

theorem packed_left (f : History C → Pair k → ℂ) (v : State C) :
    overlap (packed C f) v =
      ∑ e, ∑ p, conj (f e p) * v (p.1,e.1,e.2,slot p.2) := by
  have he (r : Fin k) (e : History C) :
      (∑ y : Visible k, conj (packed C f (r,e.1,e.2,y)) * v (r,e.1,e.2,y)) =
        ∑ j, conj (f e (r,j)) * v (r,e.1,e.2,slot j) := by
    simp [packed,slot,Fintype.sum_prod_type,ite_and,apply_ite (starRingEnd ℂ),ite_mul]
  rw [overlap, Fintype.sum_prod_type]
  conv => rhs; arg 2; ext e; rw [Fintype.sum_prod_type]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => he r (h,a)

theorem packed_pair (f g : History C → Pair k → ℂ) :
    overlap (packed C f) (packed C g) = ∑ e, overlap (f e) (g e) := by
  rw [packed_left]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro p _
  rw [packed_slot g e p]

theorem packed_weight (f : History C → Pair k → ℂ) :
    weight (packed C f) = ∑ e, weight (f e) := by
  apply Complex.ofReal_injective
  simp only [← overlap_self,packed_pair,Complex.ofReal_sum]

theorem compressed_packed (C : Protocol k n) (F : Fills k n) (b : Bit) (V : Basis k)
    (c : Bit) :
    compress C b V c (trajectory C F b c) =
      packed C (readPair (physicalKraus C F) b V c) := by
  funext ⟨i,h,a,y⟩
  rw [compress, outMap_apply, packed]
  have he (z : Visible k) := trajectory_apply C F b c i h a z
  by_cases hy : y = slot y.2.2.2
  · simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, ite_eq_left hy, he,
      readPair_apply, physicalKraus]
    rfl
  · simp [Q, hy]

namespace Location

theorem reduced_packed (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    reduced C B A b c = packed C (readPair (physicalKraus C (B.family A)) b B.V c) :=
  compressed_packed C (B.family A) b B.V c

end Location
end QuantumSwitch.Accuracy.Lower.Frame
