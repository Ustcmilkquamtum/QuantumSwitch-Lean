import Accuracy.Lower.Rare.PolySlots
import QuantumSwitch.Haar.Controls

/-!
# Holomorphic extension of the retained selected amplitudes

There is one coefficient array per complete environment record. Dropped
records have the zero polynomial, with both degree budgets set to zero.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell lines)
open QuantumSwitch.Haar (BiHom bvalue Coeffs)
open QuantumSwitch.Paper.Lower.Pattern (degree sum_degree amp amp_value amp_hom)

variable {k n r m : ℕ} [NeZero k] (C : Protocol k n) (D : Positions n)
    (P : Probability) (N : Noise k r) (b : Bit)

def coefficients (m : ℕ) (z : Log C) : Coeffs (Fin k) (Fin r) :=
  if count (pattern z.1) ≤ m then fun x y =>
    MvPolynomial.C (bell k) * amp C (freeSlots D P N z.1) z.2
      (display (b,both,both) y) (display (b,both,neither) x)
  else fun _ _ => 0

def retainedDegree (D : Positions n) (m : ℕ) (h : Fin n → Emission k) : ℕ :=
  if count (pattern h) ≤ m then (cleanAt D h).card else 0

omit [NeZero k] in
theorem degree_le (D : Positions n) (m : ℕ) (h : Fin n → Emission k) :
    retainedDegree D m h ≤ m := by
  unfold retainedDegree
  split
  · exact (clean_count D h).trans ‹_›
  · exact Nat.zero_le _

theorem coefficients_hom (m : ℕ) (z : Log C) (u v : Fin k) :
    BiHom (retainedDegree D m z.1) (retainedDegree Dᶜ m z.1)
      (coefficients C D P N b m z u v) := by
  unfold coefficients retainedDegree
  split
  · rw [← sum_degree,← sum_degree]
    have ht := amp_hom C (freeSlots D P N z.1) z.2 _ _ (free_hom D P N z.1)
      (display (b,both,both) v) (display (b,both,neither) u)
    simpa only [zero_add] using (BiHom.const (bell k)).mul ht
  · exact BiHom.zero _ _

namespace Experiment

variable (G : Experiment k r n)

theorem evaluated (z : Log C) :
    (amp C (freeSlots G.D G.P G.N z.1) z.2).map (bvalue G.W G.V) = G.actual C z := by
  rw [amp_value]
  simp only [G.free_eval,actual,physical,lines]

theorem coefficients_value (m : ℕ) (z : Log C) (u v : Fin k) :
    bvalue G.W G.V (coefficients C G.D G.P G.N b m z u v) = G.kept C m b (z,u,v) := by
  rw [coefficients]
  change _ = if count (pattern z.1) ≤ m then
    bell k * G.actual C z (display (b,both,both) v) (display (b,both,neither) u) else 0
  split
  · rw [map_mul,Paper.Lower.Pattern.value_const]
    exact congrArg (bell k * ·) (congrFun (congrFun (G.evaluated C z)
      (display (b,both,both) v)) (display (b,both,neither) u))
  · exact map_zero _

end Experiment

theorem coefficients_total [NeZero r] {ε : ℝ} (h : Simulates C D ε) (he : ε ≤ P.p^4)
    (m : ℕ) (ι : ColumnMap k r) (U : Sample k r) :
    ∑ z, Haar.sizeAt ι (coefficients C D P N b m z) U ≤ 2 * P.p^2 := by
  let G := sample D P N ι U
  refine le_trans (le_of_eq ?_) (G.kept_le h he m b)
  rw [Frame.weight_prod]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Frame.weight_prod]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Haar.ev_apply]
  exact congrArg (fun c : ℂ => ‖c‖^2) (G.coefficients_value C b m z u v)

end QuantumSwitch.Accuracy.Lower.Rare
