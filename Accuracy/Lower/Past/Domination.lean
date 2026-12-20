import Accuracy.Lower.Past.Double
import Accuracy.Lower.Past.Joins
import Accuracy.Lower.Past.Stage

/-!
# The bounded prefix test controls the actual two-output test
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave QR R_proj)

variable {k n : ℕ} {G : Type} [Fintype G] (s : Fin n)
  (B : Finset (Fin n)) (v : Wave n (Fin k) G)

def approximate (B : Finset (Fin n)) (s : Fin n) (v : Wave n (Fin k) G) :
    Wave n (Fin k) G :=
  assemble (fun t : Back k G s => best (stage k s B) (front t v))

omit [Fintype G] in
theorem front_laterAt (t : Back k G s) (i : Fin n) (hi : i ≤ s)
    (v : Wave n (Fin k) G) :
    front t (Reverse.Q s i v) = laterAt k s i (front t v) := by
  rw [laterAt,dite_eq_left hi]
  exact front_later t ⟨i,hi⟩ v

theorem clip_total (hb : ∀ i ∈ B, i ≤ s) :
    ∑ t : Back k G s, weight (clip (stage k s B) (front t v)) =
      weight (v-approximate B s v) + ∑ i ∈ B, weight (Reverse.Q s i (approximate B s v)) := by
  simp only [clip_weight,Finset.sum_add_distrib]
  congr 1
  · rw [← front_mass s (v-approximate B s v)]
    simp only [map_sub,approximate,front_assemble]
  · simp only [stage_weight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← front_mass s (Reverse.Q s i (approximate B s v))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [front_laterAt s t i (hb i hi),approximate,front_assemble]

theorem double_split (i : Fin n) (hi : s ≠ i) (w : Wave n (Fin k) G) :
    weight (Reverse.Q s i (Reverse.R i v)) ≤
      2 * (weight (Reverse.Q s i (Reverse.R i (v-w))) + weight (Reverse.Q s i w)) := by
  have h := weight_add_le (Reverse.Q s i (Reverse.R i (v-w))) (Reverse.Q s i (Reverse.R i w))
  rw [← map_add,← map_add,sub_add_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  rw [QR hi]
  exact (R_proj i).bound _

theorem clip_dominates [NeZero k] (hs : ∀ i ∈ B, i < s) (hb : B.card ≤ k^2) :
    ∑ i ∈ B, weight (Reverse.Q s i (Reverse.R i v)) ≤
      4 * ∑ t : Back k G s, weight (clip (stage k s B) (front t v)) := by
  have hn : s ∉ B := fun h => (hs s h).false
  let w := approximate B s v
  have hh := Finset.sum_le_sum fun i hi => double_split s v i (hs i hi).ne' w
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  rw [clip_total s B v (fun i hi => (hs i hi).le)]
  have hp : 0 ≤ ∑ i ∈ B, weight (Reverse.Q s i w) :=
    Finset.sum_nonneg fun _ _ => weight_nonneg _
  have hd := dual_bound s B hn hb (v-w)
  unfold w at hh hp hd
  linarith only [hh,hp,hd]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
