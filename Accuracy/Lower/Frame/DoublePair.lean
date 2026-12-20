import Accuracy.Lower.Frame.Double
import Accuracy.Lower.Frame.PairForm
import Accuracy.Lower.Frame.RecordOp

/-!
# Contracting the combined replacement against an unchanged query

The diagonal entry of the projection determines the mixed Gram
matrix in each direction. The sum in all directions is its normalized
trace. We need only the contraction bound on this trace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R : Type} [DecidableEq R] [Fintype R]
  {P : CMatrix (Pair k)} {u v w : Space C (Private k) R → ℂ} {s : Fin n}

theorem innerStep_flip {T : Register} {E : Type} [Fintype E] (A B : E → CMatrix T) :
    innerStep B A = (innerStep A B)ᴴ := by
  simp [innerStep, Matrix.conjTranspose_sum]

def meanDiag (P : CMatrix (Pair k)) : ℂ :=
  (k : ℂ)⁻¹ * ∑ l, conj (P l l * (k : ℂ)⁻¹)

theorem diag_norm {U : Type} [Fintype U] [DecidableEq U] {D : CMatrix U} (h : Bound 1 D)
    (i : U) : ‖D i i‖ ≤ 1 := by
  have he : D *ᵥ ket i = fun j => D j i := by
    funext j
    simp [ket, Matrix.mulVec, dotProduct]
  have hb := h (ket i)
  rw [he, one_mul, show weight (ket i) = 1 by
    simp [weight, ket, apply_ite (‖·‖), ite_pow]] at hb
  have hi := (Finset.single_le_sum (f := fun j => ‖D j i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
  nlinarith only [hi]

theorem meanDiag_bound [NeZero k] (hp : Bound 1 P) : ‖meanDiag P‖ ≤ 1 := by
  rw [meanDiag, norm_mul, norm_inv, Complex.norm_natCast]
  have he (l : Pair k) : ‖conj (P l l * (k : ℂ)⁻¹)‖ ≤ (k : ℝ)⁻¹ := by
    simp only [RCLike.norm_conj, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) (diag_norm hp l)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l _ => he l)) (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

variable [NeZero k]

def incoming (C : Comb (Wire k) X Y n) (R : Type) [Fintype R] [DecidableEq R]
    (b : Base (Wire k) (Private k) n) (s : Fin n) (c : Bit) (x : Fin k) :=
  replaceMap C R b s (peek (T := Wire k) (.inl (0,0,0)) (0,0,0) (1,c,x))

theorem incoming_sum (hv : v ∈ sector C R (b.before s.val)) (c : Bit) :
    ∑ x, weight (incoming C R b s c x v) ≤ weight v := by
  have h := peek_sum hv (.inl (0,0,0)) (0,0,0)
  change (∑ i : Target k, _) = _ at h
  refine le_trans ?_ h.le
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a =>
    ∑ y : Data k, weight (replaceMap C R b s (peek (T := Wire k) (.inl (0,0,0)) (0,0,0)
      (a,y)) v)) (fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _) (Finset.mem_univ 1))
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun d => ∑ x, weight (incoming C R b s d x v))
    (fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _) (Finset.mem_univ c)

namespace Geometry

theorem double_pair (G : Geometry k) (V : Basis k) (c d : Bit) (P : CMatrix (Pair k))
    (p l : Pair k) (hs : b.family s = G.kraus V)
    (h : (u,v) ∈ replacement C R b s (G.vary V c d P l))
    (hw : w ∈ sector C R (b.before s.val)) :
    overlap (recordOp C R s (G.signal c d p (unitEntry l)) u) w =
      conj (P l l * (k : ℂ)⁻¹) *
        overlap (incoming C R b s d p.2 v) (incoming C R b s c p.1 w) := by
  have hv := replacement_before h
  obtain ⟨L,hL⟩ := pairForm hv hw
  rw [← replaceMap_eq h, recordOp_replace hv]
  have he := hL (changeRecord (G.signal c d p (unitEntry l)) (G.vary V c d P l)) (b.family s)
  rw [replaceMap_self hw, hs, innerStep_flip, G.vary_mark_gram,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_single, map_smul] at he
  rw [he, incoming, incoming, hL, peek_gram]
  simp

theorem combined_pair (G : Geometry k) (V : Basis k) (c d : Bit) (P : CMatrix (Pair k))
    (p : Pair k) (hs : b.family s = G.kraus V)
    {z : Pair k → Space C (Private k) R → ℂ}
    (h : ∀ l, (z l,v) ∈ replacement C R b s (G.vary V c d P l))
    (hw : w ∈ sector C R (b.before s.val)) :
    overlap ((k : ℂ)⁻¹ • ∑ l, recordOp C R s (G.signal c d p (unitEntry l)) (z l)) w =
      meanDiag P * overlap (incoming C R b s d p.2 v) (incoming C R b s c p.1 w) := by
  rw [overlap_smul_left, overlap_sum_left, meanDiag, mul_assoc, Finset.sum_mul,
    show conj (k : ℂ)⁻¹ = (k : ℂ)⁻¹ by simp]
  exact congrArg ((k : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun l _ =>
    G.double_pair V c d P p l hs (h l) hw)

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
