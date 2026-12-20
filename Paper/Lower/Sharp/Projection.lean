import Paper.Lower.Sharp.Weak

/-!
# Separate projection and orthogonal-complement estimates in S3.6

The common factor r/√d is outside the two squared norms. Swapping the
variables and the environment indices gives the reverse order.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Haar

variable {I K R : Type} [Fintype I] [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R] (ι : K ↪ K × R)

/-- A witness to the joint Haar projection. The polynomial coefficients
are taken before multiplication by the common factor r/√d. -/
def Projection (C : ℝ) (n m q : ℕ) (F : I → Coeffs K R) : Prop :=
  ∃ p : I × R × R → BiPoly (K × R) K,
    (∀ t, Lowered n m (p t)) ∧
    (∀ t a, bip (ev ι a) (chain ι (F t.1) t.2.1 t.2.2 - ev ι (p t)) = 0) ∧
    ‖factor K R‖^2 * sqSum (fun t =>
      chain ι (F t.1) t.2.1 t.2.2 - ev ι (p t)) ≤
        2*(C+1)*((Fintype.card R:ℝ)/Fintype.card K)^2 ∧
    ‖factor K R‖^2 * sqSum (fun t =>
      invSquare (K × R) • ev ι (opened (F t.1) t.2.1 t.2.2) - ev ι (p t)) ≤
        rate (Fintype.card K) (Fintype.card R) q ^ 2 * C

variable {n m q : ℕ} {F G : I → Coeffs K R} {C : ℝ}

theorem projection (H : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hf : ∀ t a b, BiHom n m (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ 1)
    (hn : n ≤ q) (hm : m ≤ q) : Projection ι C n m q F := by
  have hd := card_gap K R hr
  have h (t : I × R × R) := chain_extracts ι hd hn hm (hf t.1) t.2.1 t.2.2
  have hs (t : I × R × R) : ∃ a b, ∃ p, Lowered n m p ∧
      Square ι (chain ι (twistAll n m (F t.1) 1 1) t.2.1 t.2.2) a b (ev ι p) :=
    (h t).split
  choose a b p hp hsq using hs
  have hphase := fun z u hz hu =>
    phased_bound ι (n := fun _ => n) (m := fun _ => m) hf hb (z := z) (u := u) hz hu
  have herr := projected_error h hphase hp (fun t => (hsq t).test)
  simp only [fun i => twistAll_one (hf i)] at hsq
  refine ⟨p,hp,?_,?_,?_⟩
  · intro t r
    rw [bip_sub,(hsq t).test,sub_self]
  · have ha := chain_residual ι hd (n := fun _ => n) (m := fun _ => m) hf hb hsq
    apply (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans
    rw [factor_sq,gap,Fintype.card_prod,Nat.cast_mul]
    simpa only [mul_one] using residual_scale (by positivity : 0 < (Fintype.card K:ℝ))
      (by exact_mod_cast hr : 2 ≤ (Fintype.card R:ℝ)) zero_le_one H.nonneg H.block
  · apply (mul_le_mul_of_nonneg_left herr (sq_nonneg _)).trans
    have hc := correction_le (Fintype.card (K × R)) q q
    have hn' := correction_nonneg (Fintype.card (K × R)) q q
    rw [factor_sq,mul_one,mul_comm _ (correction _ _ _ ^ 2 * _),mul_assoc,mul_comm (meanCap ι)]
    unfold rate
    rw [← Fintype.card_prod]
    exact (mul_le_mul_of_nonneg_left H.paired (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn' hc 2) H.nonneg)

/-- Both projected orders. The second polynomial is evaluated at the
swapped Haar pair, as in Haar.exchange_value and Haar.exchange_open. -/
theorem projection_orders (H : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hf : ∀ t a b, BiHom n m (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ 1)
    (hg : ∀ t a b, BiHom n m (G t a b)) (hc : ∀ Y, ∑ t, sizeAt ι (G t) Y ≤ 1)
    (hn : n ≤ q) (hm : m ≤ q) :
    Projection ι C n m q F ∧ Projection ι C m n q (fun t => exchanged (G t)) := by
  refine ⟨projection ι H hr hf hb hn hm,projection ι H hr ?_ ?_ hm hn⟩
  · exact fun t a b => (hg t a b).exchange_degree
  · intro Y
    simpa only [exchange_size] using hc Y.swap

end QuantumSwitch.Paper.Lower.Sharp
