import Accuracy.Lower.Frame.Decode

/-!
# Inverse-metric filters for private X and Y tests

After decoding one input colour, the tested coordinate is exposed
and the unused coordinate is placed back in a fixed orthogonal part
of the record. The embedding is isometric. The operator-norm cost of
this local extraction is at most two, independently of the dimension.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped Kronecker ComplexConjugate

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

def store (k : ℕ) : Matrix (Private k) (Fin k) ℂ :=
  Matrix.of fun p i => if p = Sum.inl (0,i,i) then 1 else 0

theorem store_iso (k : ℕ) : (store k)ᴴ * store k = 1 := by
  ext i j
  simp [Matrix.mul_apply, store, Matrix.one_apply, eq_comm]

theorem iso_weight {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {M : Matrix B A ℂ} (h : Mᴴ * M = 1) (u : A → ℂ) :
    weight (M *ᵥ u) = weight u := by
  apply Complex.ofReal_injective
  rw [← overlap_self, ← overlap_self u, adjoint_pair M, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

theorem iso_tensor {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq C] {L : Matrix B A ℂ} {M : Matrix D C ℂ}
    (hL : Lᴴ * L = 1) (hM : Mᴴ * M = 1) :
    (L ⊗ₖ M)ᴴ * (L ⊗ₖ M) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hL, hM,
    Matrix.one_kronecker_one]

theorem iso_id (A : Type) [Fintype A] [DecidableEq A] :
    (1 : CMatrix A)ᴴ * 1 = 1 := by simp

/-- True exposes X and false exposes Y. -/
def axis (k : ℕ) (x : Bool) : Pair k ≃ Pair k :=
  if x then Equiv.refl _ else Equiv.prodComm _ _

def core (x : Bool) (B : Matrix (S × Fin k) R ℂ) : Matrix (S × Fin k) (R × Pair k) ℂ :=
  Matrix.of fun p q => if p.2 = (axis k x q.2).2 then B (p.1,(axis k x q.2).1) q.1 else 0

namespace Geometry

def extract (G : Geometry k) (d : Bit) (x : Bool) :
    Matrix (Fin k × Private k) (Private k) ℂ :=
  ((1 : CMatrix (Fin k)) ⊗ₖ store k) * Matrix.of (fun p e => G.decode d (axis k x p) e)

theorem extract_bound (G : Geometry k) (d : Bit) (x : Bool) :
    Bound 4 (G.extract d x) := by
  intro u
  rw [extract, ← Matrix.mulVec_mulVec, iso_weight (iso_tensor (iso_id _) (store_iso k))]
  exact ((G.decode_bound d).permute (Equiv.refl _) (axis k x)) u

def filterTest (G : Geometry k) (d : Bit) (x : Bool) (B : Matrix (S × Fin k) R ℂ) :
    Matrix (S × Private k) (R × Private k) ℂ :=
  contract B (G.extract d x)

theorem filter_factor (G : Geometry k) (d : Bit) (x : Bool) (B : Matrix (S × Fin k) R ℂ) :
    G.filterTest d x B =
      ((1 : CMatrix S) ⊗ₖ store k) * (core x B * ((1 : CMatrix R) ⊗ₖ G.decode d)) := by
  ext ⟨s,a⟩ ⟨r,e⟩
  simp [filterTest, contract, extract, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases x <;> simp [axis, core, ite_mul, mul_left_comm]

theorem filter_seen (G : Geometry k) (V : Basis k) (d : Bit) (x : Bool)
    (B : Matrix (S × Fin k) R ℂ) (u : R × Target k → ℂ) :
    weight (seen (G.kraus V) (G.filterTest d x B) *ᵥ u) =
      weight (seen (rawQuery V d) (core x B) *ᵥ u) := by
  rw [filter_factor, seen_comp, decode_seen, ← Matrix.mulVec_mulVec,
    iso_weight (iso_tensor (iso_tensor (iso_id S) (store_iso k)) (iso_id _))]

omit [DecidableEq R] [DecidableEq S] in
theorem filter_sum {T X Y : Register} {n : ℕ} {c : Comb T X Y n}
    (G : Geometry k) (d : Bit) (x : Bool) {B : Matrix (S × Fin k) R ℂ}
    {a : ℝ} (hb : Bound a B)
    (I : Finset (Fin n)) (v : Space c (Private k) R → ℂ) :
    ∑ s ∈ I, weight (touch c s (G.filterTest d x B) v) ≤
      4 * ((k : ℝ) + I.card) * (a * weight v) := by
  simpa only [filterTest, Fintype.card_fin] using
    spectator hb (G.extract_bound d x) (by norm_num) I v

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
