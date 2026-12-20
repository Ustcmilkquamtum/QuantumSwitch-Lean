import Accuracy.Lower.Past.Local

/-!
# Local purification after arbitrary past records
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} {s : Fin n} (C : Protocol k n)
  (F : Operations k n) (b : Bit) (S : Mask)

abbrev Output (C : Protocol k n) (s : Fin n) := (J s → Emission k) × C.env × View k

def future (ω : I s → Flag) (x : Head k s) (t : Output C s) : ℂ :=
  trajectory C F b S (x.1, history ω x t.1,t.2.1,t.2.2)

variable [NeZero k] (ω ω' : I s → Flag)

theorem future_gram (x y : Head k s) :
    overlap (future C F b S ω x) (future C F b S ω' y) =
      conj (bell k) * bell k * Frame.gram C (pin F ω x) (pin F ω' y)
        (Rare.display (b,S,neither) x.1) (Rare.display (b,S,neither) y.1) := by
  rw [pin_gram,overlap,Fintype.sum_prod_type,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [future,future,trajectory_apply,trajectory_apply,Matrix.conjTranspose_apply,
    Complex.star_def,map_mul]
  ring

variable (G : Experiment k r n)

theorem future_overlap (hω : ω (endAt s) = replace) (hω' : ω' (endAt s) = replace)
    (x y : Head k s) (i j : Fin k) :
    overlap (future C G.run.family b S ω (setY x i))
        (future C G.run.family b S ω' (setY y j)) =
      if i = j then overlap (future C G.run.family b S ω (setY x 0))
        (future C G.run.family b S ω' (setY y 0)) else 0 := by
  rw [future_gram,future_gram,pin_kernel ω ω' G C hω hω']
  split
  · rfl
  · simp

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
