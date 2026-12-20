import QuantumSwitch.Haar.Contraction

/-! # Laplacian on a row contraction -/

open QIT Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype K] [DecidableEq K] (ι : K ↪ E)

/-- In the second summand of the product rule we replace one column label. -/
def sweep (f : K → Poly E K) (u : K) : Poly E K :=
  ∑ i, R u i (f i)

def divergencePoly (a : E) (f : K → Poly E K) : Poly E K :=
  ∑ i, pderiv (a,i) (f i)

omit [DecidableEq K] [Nonempty E] [DecidableEq E] [Fintype E] in
theorem divergence_degree {m : ℕ} {f : K → Poly E K} (hf : ∀ i, (f i).IsHomogeneous m)
    (a : E) :
    (divergencePoly a f).IsHomogeneous (m-1) ∧ (m = 0 → divergencePoly a f = 0) := by
  exact ⟨IsHomogeneous.sum _ _ _ (fun i _ => (homogeneous_derivative _ (hf i)).1),
    fun h => sum_eq_zero fun i _ => (homogeneous_derivative _ (hf i)).2 h⟩

omit [Nonempty E] [DecidableEq K] in
theorem gap_cast :
    ((unused ι).card : ℂ) = (gap E K : ℂ) := by
  rw [card_unused,Nat.cast_sub (Fintype.card_le_of_embedding ι),gap]
  simp

theorem strip_sum (a : E) (i : K) (p : Poly E K) (V : Frame E) :
    ∑ z ∈ unused ι, D z (ι i) (strip ι a z p) V =
      (gap E K : ℂ) * (conj (V.val a (ι i)) * evaluate ι p V) +
      (∑ u, conj (V.val a (ι u)) * evaluate ι (R u i p) V) -
        evaluate ι (pderiv (a,i) p) V := by
  simp only [D_strip,sum_sub_distrib,sum_const,nsmul_eq_mul,gap_cast]
  simp only [recover_derivative]
  rw [sum_columns ι
    (fun z => conj (V.val a z) * D z (ι i) (evaluate ι p) V)]
  simp only [D_inside]
  abel

theorem slice_laplacian (a : E) (f : K → Poly E K) (V : Frame E) :
    ∑ i, ∑ z ∈ unused ι, D z (ι i) (strip ι a z (f i)) V =
      (gap E K : ℂ) * slice ι a f V + slice ι a (sweep f) V -
        evaluate ι (divergencePoly a f) V := by
  simp only [strip_sum,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun i u => conj (V.val a (ι u)) * evaluate ι (R u i (f i)) V)]
  simp only [slice,sweep,divergencePoly,evaluate,map_sum,mul_sum]

theorem energy_slice (a : E) (f : K → Poly E K) {g : Func E} (hg : Regular g) :
    energy ι g (slice ι a f) =
      pairing g (fun V => (gap E K : ℂ) * slice ι a f V + slice ι a (sweep f) V -
        evaluate ι (divergencePoly a f) V) := by
  have ht (i : K) (z : E) := ((regular_strip ι a z (f i)).hasD z (ι i)).continuous_first
  simp_rw [← slice_laplacian]
  rw [pairing_sum hg.continuous univ
    (F := fun i V => ∑ z ∈ unused ι, D z (ι i) (strip ι a z (f i)) V)
    (fun i _ => continuous_finsetSum _ fun z _ => ht i z)]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_sum hg.continuous (unused ι)
    (F := fun z => D z (ι i) (strip ι a z (f i))) (fun z _ => ht i z)]
  refine sum_congr rfl fun z hz => ?_
  rw [D_slice ι a f i hz,pairing_D _ _ hg (regular_strip ι a z (f i))]

end QuantumSwitch.Haar
