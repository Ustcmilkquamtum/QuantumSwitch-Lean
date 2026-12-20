import Accuracy.Lower.Rare.Signals

/-!
# Orthogonal decompositions by the private label

Amplitude truncation is diagonal in the spectator index. Hence
correlations lose only the product of the two discarded norms.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_prod)
open scoped Matrix.Norms.L2Operator

variable {E I X Y : Type} [Fintype E] [Fintype I] [Fintype X] [Fintype Y]
    {k n : ℕ}

def filterVec (D : Finset E) [DecidableEq E] (v : E × X → ℂ) (p : E × X) : ℂ :=
  if p.1 ∈ D then v p else 0

def restrictVec (e : I ↪ E) (v : E × X → ℂ) (p : I × X) : ℂ := v (e p.1,p.2)

variable [DecidableEq E]

theorem split_correlation (D : Finset E) (S T : Matrix X Y ℂ) (v w : E × X → ℂ) :
    correlation S T v w =
      correlation S T (filterVec D v) (filterVec D w) +
        correlation S T (v - filterVec D v) (w - filterVec D w) := by
  rw [correlation_sum,correlation_sum,correlation_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ D <;> simp [filterVec,he,overlap,Matrix.mulVec,dotProduct]

theorem split_mass (D : Finset E) (v : E × X → ℂ) :
    weight v = weight (filterVec D v) + weight (v - filterVec D v) := by
  rw [weight_prod,weight_prod (filterVec D v),weight_prod (v - _),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ D <;> simp [filterVec,he,weight]

theorem restricted_correlation (e : I ↪ E) (S T : Matrix X Y ℂ) (v w : E × X → ℂ) :
    correlation S T (filterVec (univ.map e) v) (filterVec (univ.map e) w) =
      correlation S T (restrictVec e v) (restrictVec e w) := by
  rw [correlation_sum,correlation_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map e)),Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro i _
    simp [filterVec,restrictVec]
  · intro i _ hi
    simp [filterVec,hi,overlap,Matrix.mulVec,dotProduct]

theorem restricted_mass (e : I ↪ E) (v : E × X → ℂ) :
    weight (filterVec (univ.map e) v) = weight (restrictVec e v) := by
  rw [weight_prod,weight_prod (restrictVec e v)]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map e)),Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro i _
    simp [filterVec,restrictVec]
  · intro i _ hi
    simp [filterVec,hi,weight]

theorem trim_filter (C : Protocol k n) (m : ℕ) (v : Vector C) :
    trim C m v = filterVec (Finset.univ.filter (fun z : Log C => count (pattern z.1) ≤ m)) v := by
  funext z
  simp [trim,filterVec]

theorem trim_correlation [DecidableEq Y] [NeZero k] {r m : ℕ} (G : Experiment k r n)
    (C : Protocol k n) (hm : 0 < m) (hn : 16*n*G.P.p ≤ m)
    (S T : Matrix (Pair k) Y ℂ) :
    ‖correlation S T (G.output C 1) (G.output C 0) -
      correlation S T (G.kept C m 1) (G.kept C m 0)‖ ≤ cost S T * ((4:ℝ)⁻¹)^m := by
  let D := Finset.univ.filter (fun z : Log C => count (pattern z.1) ≤ m)
  have he (b : Bit) : filterVec D (G.output C b) = G.kept C m b :=
    (trim_filter C m (G.output C b)).symm
  rw [split_correlation D S T (G.output C 1),he,he,add_sub_cancel_left]
  refine (correlation_le S T _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add (G.keep_error C hm hn 1)
    (G.keep_error C hm hn 0)) (cost_pos S T).le
  linarith only [h]

end QuantumSwitch.Accuracy.Lower.Rare
