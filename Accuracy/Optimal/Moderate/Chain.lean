import Accuracy.Optimal.Moderate.Oracle
import Accuracy.Lower.Frame.ControlTest

/-! # The ideal rare branch, its mass and the two-order interference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ}

/-- The first two indices are the Bell reference and the stripped answer. -/
def chain (p : ℝ) (A B : Geometry k) (r : Pair k) (e : Private k × Private k) : ℂ :=
  (coeff p * bell k ^ 3) * ∑ x,
    left (A.recVec 0 r.1 x) e.1 * left (B.recVec 1 x r.2) e.2

theorem chain_pair {p : ℝ} (hp : 0 ≤ p) (A B : Geometry k) (r s : Pair k) :
    overlap (chain p A B r) (chain p A B s) =
      (p : ℂ) * ((k : ℂ)⁻¹)^3 * ∑ x, ∑ y,
        overlap (A.recVec 0 r.1 x) (A.recVec 0 s.1 y) *
        overlap (B.recVec 1 x r.2) (B.recVec 1 y s.2) := by
  let U (x : Fin k) := left (B := Record k) (B.recVec 1 x r.2)
  let V (x : Fin k) := left (B := Record k) (B.recVec 1 x s.2)
  let W (x : Fin k) := left (B := Record k) (A.recVec 0 r.1 x)
  let Z (x : Fin k) := left (B := Record k) (A.recVec 0 s.1 x)
  have he := tensor_pair (coeff p * bell k ^ 3) U V W Z
  rw [overlap, Fintype.sum_prod_type]
  rw [map_mul, map_pow, conj_coeff, conj_bell, mul_mul_mul_comm, coeff_sq hp,
    ← mul_pow, bell_sq] at he
  simpa only [U,V,W,Z,left_pair,chain,mul_comm] using he

theorem chain_weight [NeZero k] {p : ℝ} (hp : 0 ≤ p) (A B : Geometry k) :
    ∑ e, weight (fun r => chain p A B r e) = p := by
  apply Complex.ofReal_injective
  simp only [weight, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  have h (r : Pair k) :
      (∑ e, ((‖chain p A B r e‖^2 : ℝ) : ℂ)) = (p : ℂ) * ((k : ℂ)⁻¹)^3 * k := by
    rw [← Complex.ofReal_sum]
    change (weight (chain p A B r) : ℂ) = _
    rw [← overlap_self, chain_pair hp]
    simp [Geometry.rec_same]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

/-- This formula fixes the reshuffling and conjugation of both metrics. -/
theorem chain_cross {p : ℝ} (hp : 0 ≤ p) (A B : Geometry k) (i j o v : Fin k) :
    overlap (chain p A B (i,o)) (fun e => chain p B A (v,j) e.swap) =
      (p : ℂ) * ((k : ℂ)⁻¹)^3 * ∑ x, ∑ y,
        A.Z (i,y) (x,j) * conj (B.Z (v,x) (y,o)) := by
  let U (x : Fin k) := left (B := Record k) (B.recVec 1 x o)
  let V (y : Fin k) := left (B := Record k) (B.recVec 0 v y)
  let W (x : Fin k) := left (B := Record k) (A.recVec 0 i x)
  let Z (y : Fin k) := left (B := Record k) (A.recVec 1 y j)
  have he := tensor_pair (coeff p * bell k ^ 3) U V W Z
  rw [overlap, Fintype.sum_prod_type]
  rw [map_mul, map_pow, conj_coeff, conj_bell, mul_mul_mul_comm, coeff_sq hp,
    ← mul_pow, bell_sq] at he
  have hb (x y : Fin k) : overlap (U x) (V y) = conj (B.Z (v,x) (y,o)) := by
    rw [overlap_flip, left_pair, Geometry.rec_cross]
  have ha (x y : Fin k) : overlap (W x) (Z y) = A.Z (i,y) (x,j) := by
    rw [left_pair, Geometry.rec_cross]
  have hu (e f : Private k) (x : Fin k) : U x f * W x e = W x e * U x f :=
    mul_comm _ _
  have hm (x y : Fin k) :
      conj (B.Z (v,x) (y,o)) * A.Z (i,y) (x,j) =
        A.Z (i,y) (x,j) * conj (B.Z (v,x) (y,o)) := mul_comm _ _
  simp only [hb,ha,hu,hm] at he
  exact he

variable [NeZero k]

theorem first_column (G : Geometry k) (p : ℝ) (V : Basis k) (e : Private k) (c : Bit)
    (i : Fin k) (f : Target k → ℂ) :
    (∑ y, f y * query G.L p V e y (0,c,i)) =
      ∑ x, f (1,c,x) * (bell k * left (G.recVec 0 i x) e) := by
  cases e
  · simp only [query_left, display, active, ite_true, ket, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [left, Geometry.recVec]
  · simp [extra, left]

theorem last_column (G : Geometry k) (p : ℝ) (V : Basis k) (e : Private k) (c : Bit)
    (x j : Fin k) :
    (∑ y, conj (out V c j y) * query G.L p V e y (1,c,x)) =
      bell k * (coeff p * left (G.recVec 1 x j) e) := by
  cases e with
  | inl e =>
    have he : (fun y => query G.L p V (.inl e) y (1,c,x)) =
        bell k • ∑ i, (coeff p * G.recVec 1 x i e) • out V c i := by
      funext y
      simp [display,active,Geometry.recVec,Finset.sum_apply,mul_comm]
    change overlap (out V c j) (fun y => query G.L p V (.inl e) y (1,c,x)) = _
    rw [he, overlap_smul_right, overlap_sum_right]
    simp [overlap_smul_right, left]
  | inr e =>
    simp [extra, left, ket, mul_ite, out]

theorem compose_column (A B : Geometry k) (p : ℝ) (U V : Basis k)
    (e : Private k × Private k) (c : Bit) (i j : Fin k) :
    (∑ y, conj (out V c j y) *
      (bell k * (query B.L p V e.2 * query A.L p U e.1) y (0,c,i))) =
      chain p A B (i,j) e := by
  simp only [Matrix.mul_apply, first_column, Finset.mul_sum]
  rw [Finset.sum_comm, chain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = bell k ^ 2 * left (A.recVec 0 i x) e.1 *
        (∑ y, conj (out V c j y) * query B.L p V e.2 y (1,c,x)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [last_column]; ring

def ideal (p : ℝ) (A B : Location k n) (e : Private k × Private k) : CMatrix (Visible k) :=
  switchOp (query A.G.L p A.V e.1) (query B.G.L p B.V e.2)

theorem ideal_map {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n) :
    (qSwitch (channel A.G hp hu A.V) (channel B.G hp hu B.V)).map =
      MatrixMap.ofKraus (ideal p A B) :=
  qSwitch_map_eq_ofKraus _ _ (K := query A.G.L p A.V) (L := query B.G.L p B.V) rfl rfl

theorem ideal_zero (p : ℝ) (A B : Location k n) (c : Bit)
    (e : Private k × Private k) (r : Pair k) :
    readPair (ideal p A B) 0 B.V c e r = chain p A.G B.G r e := by
  rcases r with ⟨i,j⟩
  rw [readPair_apply, Fintype.sum_prod_type]
  simpa [physical, ideal, ite_mul] using compose_column A.G B.G p A.V B.V e c i j

theorem ideal_one (p : ℝ) (A B : Location k n) (c : Bit)
    (e : Private k × Private k) (r : Pair k) :
    readPair (ideal p A B) 1 A.V c e r = chain p B.G A.G r e.swap := by
  rcases r with ⟨i,j⟩
  rw [readPair_apply, Fintype.sum_prod_type]
  simpa [physical, ideal, ite_mul] using compose_column B.G A.G p B.V A.V e.swap c i j

end QuantumSwitch.Accuracy.Optimal.Moderate
