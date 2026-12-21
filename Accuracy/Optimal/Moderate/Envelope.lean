import Accuracy.Optimal.Moderate.CoinPath
import Accuracy.Optimal.Moderate.BoundaryCost

/-! # Reading the encoded boundary from the private experiment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k : ℕ} [NeZero k] {C : Protocol k n}
  {D : Fin n → Geometry k} {s t : Fin n} {c : Pattern n}

open Ensemble

def envelope (b : Bit) (U : Batch C Unit) : Table n k (Pair k × Reserve C) :=
  fun z => edge b (entry U z.1 ()) z.2.1 ((fun _ => vacuum k),z.2.2)

theorem envelope_cost (b : Bit) (U : Batch C Unit) :
    weight (envelope b U) ≤ k * weight U := by
  rw [sheet_weight,sheet_weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have he : weight (sheet U x) = weight (entry U x ()) := by
    rw [weight_prod]
    simp [sheet]
    rfl
  rw [he,← edge_mass b,weight_prod]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weight_prod (edge b _ _)]
  exact Finset.single_le_sum (f := fun h => weight
    (fun z => edge b (entry U x ()) i (h,z))) (fun _ _ => weight_nonneg _)
      (Finset.mem_univ (fun _ => vacuum k))

variable [DecidableEq (Space C (Private k) (Fin k))]

theorem envelope_average (b : Bit) (U : Batch C Unit) (I : Finset (Fin n)) :
    averaging false I (envelope b U) = envelope b (averaging false I U) := by
  funext ⟨x,i,j,g⟩
  rw [avg_eval]
  simp only [envelope,edge,pin,entry,avg_eval]
  split_ifs <;> simp

theorem envelope_sym (b : Bit) (U : Batch C Unit) (I : Finset (Fin n)) (h : ℕ) :
    symMass false I h (envelope b U) ≤ k * symMass false I h U := by
  rw [symMass,symMass,Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [envelope_average]
  exact envelope_cost b _

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem ink_kernel (D : Fin n → Geometry k) (c : Pattern n) (x : Site n → Fin k)
    (h : Words n (Private k)) :
    Words.tensor (fun t => labelled (D t)) (stained c x) h =
      kernel (coinMap D c (atPair x)) (fun _ => vacuum k) h := by
  simp [Words.tensor_entry,kernel,coinMap,vacate,atPair,stained,labelled]

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem cloud_envelope (D : Fin n → Geometry k) (c : Pattern n) (b : Bit) (v : State C) :
    cloud c (encoded D b v) =
      wave (Equiv.refl _) (envelope b ((ledger C D).vector (recordAt C D c) v)) := by
  funext ⟨x,j,g⟩
  rw [cloud_apply,wave_apply,encoded,endpoint,fibres_apply,envelope]
  erw [recordAt_entry v D c (atPair x)]
  simp only [Equiv.refl_symm,Equiv.refl_apply,edge,pin,ink_kernel]
  split_ifs <;> simp_all <;> rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
