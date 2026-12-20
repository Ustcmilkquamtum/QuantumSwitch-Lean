import Accuracy.Lower.Frame.Detector
import Accuracy.Lower.Frame.PairBound
import QuantumSwitch.Channels.Switch

/-!
# The ideal Bell chain

After compression, the same pair of private Kraus coordinates occurs
in the two control branches. Interchanging the logical order exchanges
the two exposed legs of this chain.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ}

def bellChain (A B : Geometry k) (c : Bit) (p : Pair k) (e : Private k × Private k) :=
  bell k ^ 3 * ∑ x,
    left (A.recVec c x p.1) e.1 * left (B.recVec c x p.2) e.2

theorem bellChain_swap (A B : Geometry k) (c : Bit) (p : Pair k) (e : Private k × Private k) :
    bellChain A B c p e = bellChain B A c p.swap e.swap := by
  simp only [bellChain, Prod.fst_swap, Prod.snd_swap, mul_comm]

theorem chain_pair (A B : Geometry k) (c d : Bit) (p q : Pair k) :
    overlap (bellChain A B c p) (bellChain A B d q) =
      ((k : ℂ)⁻¹)^3 * ∑ x, ∑ y,
        overlap (A.recVec c x p.1) (A.recVec d y q.1) *
        overlap (B.recVec c x p.2) (B.recVec d y q.2) := by
  let U (x : Fin k) := left (B := Record k) (B.recVec c x p.2)
  let V (x : Fin k) := left (B := Record k) (B.recVec d x q.2)
  let W (x : Fin k) := left (B := Record k) (A.recVec c x p.1)
  let Z (x : Fin k) := left (B := Record k) (A.recVec d x q.1)
  have he := tensor_pair (bell k ^ 3) U V W Z
  simp only [U,V,W,Z,left_pair, map_pow, conj_bell, ← mul_pow, bell_sq] at he
  rw [overlap, Fintype.sum_prod_type]
  simpa only [bellChain,mul_comm] using he

theorem chain_weight [NeZero k] (A B : Geometry k) (c : Bit) :
    ∑ e, weight (fun p => bellChain A B c p e) = 1 := by
  apply Complex.ofReal_injective
  simp only [weight, Complex.ofReal_sum, Complex.ofReal_one]
  rw [Finset.sum_comm]
  have h (p : Pair k) :
      (∑ e, ((‖bellChain A B c p e‖^2 : ℝ) : ℂ)) = ((k : ℂ)⁻¹)^3 * k := by
    rw [← Complex.ofReal_sum]
    change (weight (bellChain A B c p) : ℂ) = _
    rw [← overlap_self, chain_pair]
    simp [Geometry.rec_same]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem chain_cross (A B : Geometry k) (p q : Pair k) :
    overlap (bellChain A B 0 p) (bellChain A B 1 q) =
      ((k : ℂ)⁻¹)^3 * ∑ u : Pair k, A.Z u (p.1,q.1) * B.Z u (p.2,q.2) := by
  rw [chain_pair, Fintype.sum_prod_type]
  simp only [Geometry.rec_cross]

namespace Geometry

theorem first_column (G : Geometry k) (V : Basis k) (e : Private k) (c : Bit)
    (i : Fin k) (f : Target k → ℂ) :
    (∑ y, f y * G.kraus V e y (0,c,i)) =
      ∑ x, f (1,c,x) * (bell k * left (G.recVec c x i) e) := by
  simp only [kraus, Matrix.of_apply, display, record, ite_true, ket, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem last_column (G : Geometry k) (V : Basis k) (e : Private k) (c : Bit) (x j : Fin k) :
    (∑ y, conj (out V c j y) * G.kraus V e y (1,c,x)) =
      bell k * left (G.recVec c x j) e := by
  have he : (fun y => G.kraus V e y (1,c,x)) =
      bell k • ∑ i, left (G.recVec c x i) e • out V c i := by
    funext y
    simp [kraus,display,record,Finset.sum_apply,mul_comm]
  change overlap (out V c j) (fun y => G.kraus V e y (1,c,x)) = _
  rw [he, overlap_smul_right, overlap_sum_right]
  simp [overlap_smul_right]

theorem compose_column (A B : Geometry k) (U V : Basis k) (e : Private k × Private k)
    (c : Bit) (i j : Fin k) :
    (∑ y, conj (out V c j y) *
      (bell k * (B.kraus V e.2 * A.kraus U e.1) y (0,c,i))) =
      bellChain A B c (i,j) e := by
  simp only [Matrix.mul_apply, first_column, Finset.mul_sum]
  rw [Finset.sum_comm, bellChain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = bell k ^ 2 * left (A.recVec c x i) e.1 *
        (∑ y, conj (out V c j y) * B.kraus V e.2 y (1,c,x)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [last_column]; ring

end Geometry

namespace Location

def ideal (A B : Location k n) (e : Private k × Private k) : CMatrix (Visible k) :=
  switchOp (A.G.kraus A.V e.1) (B.G.kraus B.V e.2)

theorem ideal_map [NeZero k] (A B : Location k n) :
    (qSwitch (A.G.channel A.V) (B.G.channel B.V)).map = MatrixMap.ofKraus (ideal A B) :=
  qSwitch_map_eq_ofKraus _ _ (K := A.G.kraus A.V) (L := B.G.kraus B.V) rfl rfl

theorem ideal_zero (A B : Location k n) (c : Bit) (e : Private k × Private k) (p : Pair k) :
    readPair (ideal A B) 0 B.V c e p = bellChain A.G B.G c p e := by
  rcases p with ⟨i,j⟩
  rw [readPair_apply, Fintype.sum_prod_type]
  simpa [physical, ideal, ite_mul] using A.G.compose_column B.G A.V B.V e c i j

theorem ideal_one (A B : Location k n) (c : Bit) (e : Private k × Private k) (p : Pair k) :
    readPair (ideal A B) 1 A.V c e p = bellChain A.G B.G c p.swap e := by
  rcases p with ⟨i,j⟩
  rw [readPair_apply, Fintype.sum_prod_type, bellChain_swap]
  simpa [physical, ideal, ite_mul] using B.G.compose_column A.G B.V A.V e.swap c i j

end Location
end QuantumSwitch.Accuracy.Lower.Frame
