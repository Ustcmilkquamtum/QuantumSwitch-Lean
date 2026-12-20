import Accuracy.Lower.Rare.PolyAmplitude
import Paper.Lower.Pattern.Insertion

/-!
# Differentiation at two physical calls

For each private record the mixed derivative sums one insertion from
each of that record's two clean lists. Variables in a single slot cannot
contribute to both derivatives.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Experiment

open Matrix QIT Function
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell lines)
open QuantumSwitch.Haar (bvalue mixed)
open QuantumSwitch.Paper.Lower.Pattern (amp amp_value amp_positions pair)

variable {k n r : ℕ} [NeZero k] (G : Experiment k r n) (C : Protocol k n)
    (z : Log C) (a d : Variable k r)

def inserted (s t : Fin n) : CMatrix (View k) :=
  C.amp (pair s t (fun j => G.run.family j (z.1 j))
    (entryGate G.P G.N 0 a (z.1 s)) (entryGate G.P G.N 1 d (z.1 t))) z.2

theorem inserted_value (s t : Fin n) :
    (amp C (pair s t (freeSlots G.D G.P G.N z.1)
      ((entryGate G.P G.N 0 a (z.1 s)).map MvPolynomial.C)
      ((entryGate G.P G.N 1 d (z.1 t)).map MvPolynomial.C)) z.2).map
        (bvalue G.W G.V) = G.inserted C z a d s t := by
  rw [amp_value,inserted]
  congr 2
  funext j
  by_cases hs : j = s
  · subst j
    ext y x
    simp
  by_cases ht : j = t
  · subst j
    ext y x
    simp [pair,hs]
  simp only [pair,update_of_ne hs,update_of_ne ht,G.free_eval]

theorem mixed_amplitude (x y : View k) :
    bvalue G.W G.V (mixed a d (amp C (freeSlots G.D G.P G.N z.1) z.2 y x)) =
      ∑ s ∈ cleanAt G.D z.1, ∑ t ∈ cleanAt G.Dᶜ z.1, G.inserted C z a d s t y x := by
  have hr := amp_positions (.inr d) C (freeSlots G.D G.P G.N z.1) z.2 (cleanAt G.Dᶜ z.1)
    (fun t => (entryGate G.P G.N 1 d (z.1 t)).map MvPolynomial.C)
    (fun t => (free_diff G.D G.P G.N z.1 t d).2)
  have he := congrFun (congrFun hr y) x
  simp only [Matrix.map_apply,Matrix.sum_apply] at he
  rw [mixed,he,map_sum,map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hl := amp_positions (.inl a) C
    (update (freeSlots G.D G.P G.N z.1) t ((entryGate G.P G.N 1 d (z.1 t)).map
      MvPolynomial.C)) z.2 (cleanAt G.D z.1)
    (fun s => (entryGate G.P G.N 0 a (z.1 s)).map MvPolynomial.C)
    (free_left G.D G.P G.N z.1 ht d a)
  have he' := congrFun (congrFun hl y) x
  simp only [Matrix.map_apply,Matrix.sum_apply] at he'
  rw [he',map_sum]
  exact Finset.sum_congr rfl fun s _ => congrFun (congrFun (G.inserted_value C z a d s t) y) x

theorem mixed_coeff (b : Bit) (u v : Fin k) {m : ℕ} (hm : count (pattern z.1) ≤ m) :
    bvalue G.W G.V (mixed a d (coefficients C G.D G.P G.N b m z u v)) =
      ∑ s ∈ cleanAt G.D z.1, ∑ t ∈ cleanAt G.Dᶜ z.1, bell k *
        G.inserted C z a d s t (display (b,both,both) v) (display (b,both,neither) u) := by
  have hh (p : Poly k r) : mixed a d (MvPolynomial.C (bell k) * p) =
      MvPolynomial.C (bell k) * mixed a d p := by simp [mixed]
  rw [coefficients,ite_eq_left hm,hh,map_mul,Paper.Lower.Pattern.value_const,G.mixed_amplitude]
  simp only [Finset.mul_sum]

end QuantumSwitch.Accuracy.Lower.Rare.Experiment
