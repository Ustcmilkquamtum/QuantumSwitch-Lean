import QuantumSwitch.Haar.Model

/-!
# The adjoint of multiplication by a frame coordinate

Summing the right matrix-unit derivatives uses all output columns.
The product rule accounts for the dimension term. Its other term
is the difference of the two Casimir operators.
-/

open Matrix MvPolynomial QIT Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] (ι : K ↪ E)

def unused : Finset E := univ \ univ.map ι

@[simp] theorem mem_unused {j : E} : j ∈ unused ι ↔ j ∉ Set.range ι := by
  simp [unused,Set.mem_range]

theorem card_unused : (unused ι).card = Fintype.card E - Fintype.card K := by
  rw [unused,card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ]

theorem sum_columns {A : Type} [AddCommMonoid A] (f : E → A) :
    ∑ j, f j = (∑ u, f (ι u)) + ∑ j ∈ unused ι, f j := by
  rw [unused, ← sum_map, add_comm, sum_sdiff (subset_univ _)]

theorem rows (U : Frame E) (a b : E) :
    ∑ z, conj (U.val a z) * U.val b z = if b = a then 1 else 0 := by
  have hu := congrArg (fun A : CMatrix E => A b a) (Matrix.mem_unitaryGroup_iff.mp U.property)
  simpa [Matrix.mul_apply,Matrix.one_apply,mul_comm] using hu

variable [DecidableEq K] [Nonempty E]

theorem recover_derivative (a : E) (i : K) (f : Poly E K) :
    evaluate ι (pderiv (a,i) f) =
      fun U => ∑ z, conj (U.val a z) * D z (ι i) (evaluate ι f) U := by
  funext U
  simp only [D_column, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,rows,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

def adjunction (a : E) (i : K) (g : Poly E K) : Poly E K :=
  (Fintype.card E : ℂ) • (X (a,i) * g) + ∑ u, X (a,u) * R i u g

theorem divergence (a : E) (i : K) (g : Poly E K) :
    (fun U => ∑ z, D (ι i) z (fun V => V.val a z * evaluate ι g V) U) =
      evaluate ι (adjunction a i g) := by
  funext U
  simp_rw [fun z => D_mul (ι i) z (Regular.entry a z) (regular_evaluate ι g)]
  simp only [D_entry,ite_true,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_columns ι (fun z => U.val a z * D (ι i) z (evaluate ι g) U)]
  have hz (z) (hz : z ∈ unused ι) : U.val a z * D (ι i) z (evaluate ι g) U = 0 := by
    rw [D_outside ι g _ _ ((mem_unused ι).mp hz),mul_zero]
  rw [sum_eq_zero hz,add_zero]
  simp only [D_inside,evaluate,adjunction,map_add,map_sum,map_smul,smul_eq_mul,map_mul,value_X]
  rfl

theorem coordinate_adjoint (a : E) (i : K) (g f : Poly E K) :
    (full ι).ip g (pderiv (a,i) f) = (full ι).ip (adjunction a i g) f := by
  have hf := regular_evaluate ι f
  have hg := regular_evaluate ι g
  change pairing (evaluate ι g) (evaluate ι (pderiv (a,i) f)) =
    pairing (evaluate ι (adjunction a i g)) (evaluate ι f)
  rw [recover_derivative,← divergence]
  rw [pairing_sum hg.continuous univ
    (F := fun z U => conj (U.val a z) * D z (ι i) (evaluate ι f) U)
    (fun z _ => (Regular.entry a z).conj.continuous.mul (hf.hasD z (ι i)).continuous_first)]
  rw [pairing_sum_left univ
    (F := fun z => D (ι i) z (fun V => V.val a z * evaluate ι g V))
    (fun z _ => (((Regular.entry a z).mul hg).hasD (ι i) z).continuous_first) hf.continuous]
  refine sum_congr rfl fun z _ => ?_
  rw [pairing_factor]
  exact pairing_D _ _ ((Regular.entry _ _).mul hg) hf

end QuantumSwitch.Haar
