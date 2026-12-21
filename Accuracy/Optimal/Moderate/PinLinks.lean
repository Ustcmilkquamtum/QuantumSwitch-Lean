import Accuracy.Optimal.Moderate.ShiftTags

/-! # Simultaneous input and output Bell tests -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

variable {a b d j : Bit} {r : Bit → ℕ} {u v : Dense k n G}

def pinLinks (a d : Bit) (b : Bool) (v : Dense k n G) (t : Fin n) (c : Pattern n) :=
  if c t = live a d then link (socket b) (half t) (cloud c v) else 0

def Letter.preimageAt (D : Letter) (t : Fin n) : Perm (Pattern n) :=
  flipAt t (live 0 D.src) (live 1 D.dst)

def Letter.pulled (D : Letter) (v : Dense k n G) (t : Fin n) (c : Pattern n) :=
  rewire (turn D.adj t) (pinLinks 0 D.src D.adj v t (D.preimageAt t c))

def rowRate (k h : ℕ) : ℝ := ((k:ℝ) + h) / k

theorem rowRate_nonneg (k h : ℕ) : 0 ≤ rowRate k h := by unfold rowRate; positivity

variable [Fintype G] [NeZero k]

theorem imprint_pair (D : Letter) (t : Fin n) (u v : Dense k n G) (c : Pattern n) :
    overlap (cloud c u) (cloud c (imprint D t v)) =
    (8*k:ℂ) * overlap (pinLinks 1 D.dst (!D.adj) u t c) (D.pulled v t c) := by
  simp only [cloud_imprint,Letter.pulled,pinLinks,pinLinks,Letter.preimageAt,flipAt_src]
  split
  next he =>
    rw [overlap_smul_right,bellMove_pair,flipAt_eq he]
  next => simp

theorem imprint_adjoint (D : Letter) (t : Fin n) (u v : Dense k n G) :
    overlap u (imprint D t v) = overlap (retreat D t u) v := by
  rw [cloud_overlap,cloud_overlap]
  conv => rhs; rw [← Equiv.sum_comp (D.preimageAt t)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [cloud_imprint,cloud_retreat,Letter.preimageAt,flipAt_src]
  split
  next he =>
    rw [overlap_smul_right,bellMove_adjoint,overlap_smul_left,flipped_update _ _ _ he,
      flipAt_eq he,map_mul,map_natCast,map_ofNat]
  next => simp

omit [NeZero k] in
theorem pulled_weight (D : Letter) (t : Fin n) (v : Dense k n G) :
    ∑ c, weight (D.pulled v t c) = ∑ c, weight (pinLinks 0 D.src D.adj v t c) := by
  simp only [Letter.pulled,rewire_weight]
  exact Equiv.sum_comp (D.preimageAt t) (fun c => weight (pinLinks 0 D.src D.adj v t c))

theorem Stable.pin_cost (hv : Stable a r v) (d : Bit) (hd : 0 < r d) (b : Bool)
    (X : Finset (Fin n)) :
    ∑ t ∈ X, ∑ c, weight (pinLinks a d b v t c) ≤ rowRate k (r d) * weight v := by
  rw [Finset.sum_comm,cloud_weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hn (i) : ys (bandAt c a d) i ≠ socket b := (socket_half b _).symm
  have hc := capped_links (ys (bandAt c a d)) hn hd _ (hv c d)
  rw [Fintype.card_fin] at hc
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
    (fun _ _ _ => weight_nonneg _)).trans ?_
  have hz : ∑ t, weight (pinLinks a d b v t c) =
      ∑ t ∈ bandAt c a d, weight (link (socket b) (half t) (cloud c v)) := by
    rw [bandAt,Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pinLinks]
    split <;> simp [weight]
  rw [hz,← sum_inside]
  exact hc


end QuantumSwitch.Accuracy.Optimal.Moderate
