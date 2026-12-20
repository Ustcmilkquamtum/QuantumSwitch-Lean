import Paper.Lower.Reverse.Replacement
import Paper.Lower.Reverse.Sites

/-!
# Purification of a deterministic comb with arbitrary unreplaced slots
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {n : ℕ} {T X L : Register}

theorem exists_filling (I : Finset (Fin n)) [Nonempty T] (A : Fin n → Channel T T) :
    ∃ b : Base T (T × T) n, (∀ i ∈ I, b.family i = replaced T) ∧
      ∀ i ∉ I, (A i).map = MatrixMap.ofKraus (b.family i) := by
  choose K hK using fun i => MatrixMap.exists_kraus_of_choi_psd (A i).map (A i).completelyPositive
  let b : Base T (T × T) n := {
    family := fun i => if i ∈ I then replaced T else K i
    iso := by
      intro i
      split
      · exact replaced_iso T
      · have h : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (K i)) :=
          hK i ▸ (A i).tracePreserving
        simpa [innerStep, MatrixMap.krausAdjoint] using
          MatrixMap.krausAdjoint_one_of_tracePreserving (K i) h }
  exact ⟨b,fun i hi => ite_eq_left hi,fun i hi => by simpa [b,hi] using hK i⟩

variable (c : Comb T X (L.tensor T) n)

/-- Retain the reference, all slot records and the final circuit environment. -/
def prepared (A : Family T (T × T) n) (z : T × X → ℂ) : History c :=
  ∑ i : T × X, z i • atom c A i.1 i.2

theorem prepared_apply (A : Family T (T × T) n) (z : T × X → ℂ)
    (r : T) (h : Fin n → T × T) (k : c.env) (y : L × T) :
    prepared c A z (r,h,k,y) = ∑ x, z (r,x) * lines c A h k y x := by
  simp [prepared, Fintype.sum_prod_type, Finset.sum_apply, atom]

theorem prepared_mem (b : Base T (T × T) n) (z : T × X → ℂ) :
    prepared c b.family z ∈ sector c T (b.before 0) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact atom_mem (fun _ _ => rfl : b.before 0 b.family) _ _

theorem prepared_overlap (b : Base T (T × T) n) (z w : T × X → ℂ) :
    overlap (prepared c b.family z) (prepared c b.family w) = overlap z w := by
  have he (i j : T × X) :
      overlap (atom c b.family i.1 i.2) (atom c b.family j.1 j.2) =
      if i = j then 1 else 0 := by
    rw [atom_pair, gram_one c _ _ b.iso, Matrix.one_apply]
    simp only [Prod.ext_iff, ite_and]
  simp only [prepared, overlap_sum_left, overlap_sum_right, overlap_smul_left,
    overlap_smul_right, he]
  simp [overlap, mul_comm]

theorem prepared_weight (b : Base T (T × T) n) (z : T × X → ℂ) :
    weight (prepared c b.family z) = weight z := by
  apply Complex.ofReal_injective
  rw [← overlap_self, ← overlap_self, prepared_overlap]

end

end QuantumSwitch.Paper.Lower.Reverse
