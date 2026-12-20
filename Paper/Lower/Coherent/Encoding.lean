import Paper.Lower.Coherent.Arm

/-!
# Slice isometries for the direct sum over the two vacant positions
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

variable {m n : ℕ} {S R : Type}

abbrev Slices (S R : Type) (m n : ℕ) :=
  Fin (m+1) → Fin (n+1) → S × Words m R × Words n R → ℂ

def encode (h : Slices S R m n) (v : S × Input R m n) : ℂ :=
  h v.2.1.1 v.2.2.1 (v.1,chrono R v.2.1.1 v.2.1.2,chrono R v.2.2.1 v.2.2.2)

theorem encode_sub (h g : Slices S R m n) :
    encode h - encode g = encode (fun p t => h p t - g p t) := rfl

variable [Fintype S] [Fintype R]

theorem regroup {K : Type} [AddCommMonoid K] (g : S × Input R m n → K) :
    (∑ x, g x) = ∑ p : Fin (m+1), ∑ t : Fin (n+1), ∑ s, ∑ a, ∑ b, g (s,(p,a),(t,b)) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl (fun a _ => Finset.sum_comm)) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem encode_weight (h : Slices S R m n) :
    weight (encode h) = ∑ p, ∑ t, weight (h p t) := by
  rw [weight,regroup]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [weight,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (chrono R p) _ _ fun a => ?_
  exact Fintype.sum_equiv (chrono R t) _ _ fun _ => rfl

theorem encode_overlap (h g : Slices S R m n) :
    overlap (encode h) (encode g) = ∑ p, ∑ t, overlap (h p t) (g p t) := by
  rw [overlap,regroup]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [overlap,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (chrono R p) _ _ fun a => ?_
  exact Fintype.sum_equiv (chrono R t) _ _ fun _ => rfl

variable {X Y : Type}

omit [Fintype S] in
theorem bundle_entries (M : Matrix X (Domain R m) ℂ)
    (N : Matrix Y (Domain R n) ℂ)
    (h : Slices S R m n) (s : S) (a : X) (b : Y) :
    bundle (M ⊗ₖ N) (encode h) (s,a,b) =
      ∑ p, ∑ t, ∑ x, ∑ y, M a (p,x) * N b (t,y) *
        h p t (s,chrono R p x,chrono R t y) := by
  simp only [bundle,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  rfl

end

end QuantumSwitch.Paper.Lower.Coherent
