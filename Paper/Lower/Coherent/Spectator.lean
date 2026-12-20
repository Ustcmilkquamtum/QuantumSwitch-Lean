import Paper.Lower.Coherent.Compression
import Paper.Lower.Coherent.Deviation

/-!
# Two-list coherent estimates with arbitrary spectator wires
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {S X Y : Type} [Fintype X]

def bundle (M : Matrix Y X ℂ) (u : S × X → ℂ) (z : S × Y) : ℂ :=
  (M *ᵥ fun x => u (z.1,x)) z.2

variable [Fintype S]

theorem overlap_prod (u v : S × X → ℂ) :
    overlap u v = ∑ s, overlap (fun x => u (s,x)) (fun x => v (s,x)) := by
  simp only [overlap, Fintype.sum_prod_type]

variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {m n k q : ℕ}

theorem mass (hk : (k : ℝ) / Fintype.card R ≤ 1/2) (v : S × Input R m n → ℂ) :
    weight v ≤ 4 * weight (bundle (insertions R m n) v) +
      weight (v - bundle (P R m n k) v) := by
  rw [weight_prod,weight_prod,weight_prod, Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  exact input_le (P_adjoint R m n k) (P_square R m n k) (floor R m n k hk)
    (J := insertions R m n) (fun x => v (s,x))

theorem compare (hm : m ≤ q) (hn : n ≤ q) (k : ℕ) (u v : S × Input R m n → ℂ) :
    ‖overlap (bundle (insertions R m n) u) (bundle (insertions R m n) v) - overlap u v‖ ≤
      (2 * ((k : ℝ) / Fintype.card R) + ((k : ℝ) / Fintype.card R)^2) *
        ((weight u + weight v) / 2) +
      ((1 + (q : ℝ) / Fintype.card R)^2 + 1) *
        ((weight (u - bundle (P R m n k) u) + weight (v - bundle (P R m n k) v)) / 2) := by
  rw [overlap_prod,overlap_prod,← Finset.sum_sub_distrib]
  rw [weight_prod,weight_prod,weight_prod,weight_prod,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  exact overlap_estimate (J := insertions R m n)
    (P_adjoint R m n k) (P_square R m n k) (reduces R m n k)
    (deviation R m n k) (global_bound R hm hn) (fun x => u (s,x)) (fun x => v (s,x))

end

end QuantumSwitch.Paper.Lower.Coherent
