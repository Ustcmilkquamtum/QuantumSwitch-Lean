import Accuracy.Lower.Frame.Readout
import Accuracy.Lower.Frame.Projection

/-!
# Recovering the raw private coordinates

The inverse filter for a chosen colour kills the reset branch and
cancels L on each active private record. Cancelling before evaluating
a local effect makes the fresh X or Y coordinate explicit.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {k : ℕ}

def rawQuery (V : Basis k) (d : Bit) (p : Pair k) : CMatrix (Target k) :=
  Matrix.of fun y u =>
    if d = u.2.1 then
      if u.1 = 0 then
        if p.2 = u.2.2 then bell k * ket (1,d,p.1) y else 0
      else if u.1 = 1 then
        if p.1 = u.2.2 then bell k * out V d p.2 y else 0
      else 0
    else 0

namespace Geometry

def decode (G : Geometry k) (d : Bit) : Matrix (Pair k) (Private k) ℂ :=
  Matrix.of fun r => Sum.elim (fun e => G.R (d,r) e) (fun _ => 0)

theorem decode_bound (G : Geometry k) (d : Bit) : Bound 4 (G.decode d) := by
  intro v
  let w := fun e => v (.inl e)
  have he : G.decode d *ᵥ v = fun r => (G.R *ᵥ w) (d,r) := by
    funext r
    simp [decode, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w]
  have hb : Bound 4 G.R := (Bound.of_norm _).mono (by nlinarith [G.bound, norm_nonneg G.R])
  have hp := hb w
  rw [weight_prod] at hp
  rw [he]
  refine (Finset.single_le_sum (f := fun c => weight (fun r => (G.R *ᵥ w) (c,r)))
     (fun _ _ => weight_nonneg _) (Finset.mem_univ d)).trans (hp.trans ?_)
  have hz : weight v = weight w + weight (fun e => v (.inr e)) := by
    simp only [weight, Fintype.sum_sum_type, w]
  rw [hz]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nonneg _)) (by norm_num)

theorem decode_left (G : Geometry k) (d c : Bit) (p : Pair k) (x i : Fin k) :
    (G.decode d *ᵥ left (G.recVec c x i)) p =
      if (d,p) = (c,x,i) then 1 else 0 := by
  have h := G.rec_recover c x i (d,p)
  simpa [decode, left, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h

theorem decode_right (G : Geometry k) (d : Bit) (v : Record k → ℂ) :
    G.decode d *ᵥ right v = 0 := by
  funext e
  simp [decode, right, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem decode_kraus (G : Geometry k) (V : Basis k) (d : Bit) (p : Pair k) (y u : Target k) :
    ∑ e, G.decode d p e * G.kraus V e y u = rawQuery V d p y u := by
  have he : ∑ e, G.decode d p e * G.kraus V e y u =
      bell k * ∑ j, display V u j y * (G.decode d *ᵥ G.record u j) p := by
    simp only [kraus, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [he]
  rcases u with ⟨s,c,i⟩
  rcases p with ⟨x,z⟩
  fin_cases s <;> by_cases hc : d = c <;>
    simp [display, record, decode_left, decode_right, rawQuery, hc, ite_and, mul_ite]

theorem decode_seen {R S : Type} [Fintype R] [DecidableEq R]
    (G : Geometry k) (V : Basis k) (d : Bit) (M : Matrix S (R × Pair k) ℂ) :
    seen (G.kraus V) (M * ((1 : CMatrix R) ⊗ₖ G.decode d)) =
      seen (rawQuery V d) M := by
  ext ⟨a,y⟩ ⟨r,x⟩
  have he (e : Private k) : (M * ((1 : CMatrix R) ⊗ₖ G.decode d)) a (r,e) =
      ∑ p, M a (r,p) * G.decode d p e := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  simp only [seen, Matrix.of_apply, he, ← decode_kraus G V d, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
