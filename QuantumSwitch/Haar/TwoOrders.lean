import QuantumSwitch.Haar.OrbitBound
import QuantumSwitch.Haar.Exchange

/-! # The mixed-derivative estimate for either logical order -/

open QIT Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {I K R : Type} [Fintype I]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R] [Nonempty R]
  (ι : K ↪ K × R) {n m : I → ℕ} {F : I → Coeffs K R} {B : ℝ} {N M : ℕ}

def mismatch (ι : K ↪ K × R) (N M : ℕ) (B : ℝ) : ℝ :=
  Fintype.card R * (meanBlock ι + 1) * B / gap (K × R) K +
    correction (Fintype.card (K × R)) N M ^ 2 * (meanCap ι * B)

theorem chain_error (hd : Fintype.card K < Fintype.card (K × R))
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    (hn : ∀ i, n i ≤ N) (hm : ∀ i, m i ≤ M) :
    sqSum (fun t : I × R × R => chain ι (F t.1) t.2.1 t.2.2 -
      invSquare (K × R) • ev ι (opened (F t.1) t.2.1 t.2.2)) ≤ mismatch ι N M B := by
  have h (t : I × R × R) := chain_extracts ι hd (hn t.1) (hm t.1) (hf t.1) t.2.1 t.2.2
  have he (t : I) := twistAll_one (hf t)
  have hr : ∀ (a b : I × R × R → Cont (K × R)) (p : I × R × R → BiPoly (K × R) K),
      (∀ t, Square ι (chain ι (twistAll (n t.1) (m t.1) (F t.1) 1 1) t.2.1 t.2.2)
        (a t) (b t) (ev ι (p t))) →
      sqSum (fun t => chain ι (twistAll (n t.1) (m t.1) (F t.1) 1 1) t.2.1 t.2.2 - ev ι (p t)) ≤
        Fintype.card R * (meanBlock ι + 1) * B / gap (K × R) K := by
    intro a b p hp
    simp only [he] at hp ⊢
    exact chain_residual ι hd hf hb hp
  simpa only [he,mismatch] using
    extraction_error h (fun _ _ hz hw => phased_bound ι hf hb hz hw) hr

def amplitude0 (F : Coeffs K R) (W V : StiefelArray K R) (i j : R) : ℂ :=
  ∑ a, ∑ b, ∑ c, conj (W (c,i) a) * conj (V (b,j) c) * bvalue W V (F a b)

def amplitude1 (F : Coeffs K R) (W V : StiefelArray K R) (i j : R) : ℂ :=
  ∑ a, ∑ b, ∑ c, conj (V (c,j) a) * conj (W (b,i) c) * bvalue W V (F a b)

def defect0 (F : Coeffs K R) (W V : StiefelArray K R) (i j : R) : ℂ :=
  amplitude0 F W V i j - invSquare (K × R) * bvalue W V (opened F i j)

def defect1 (F : Coeffs K R) (W V : StiefelArray K R) (i j : R) : ℂ :=
  amplitude1 F W V i j - invSquare (K × R) * bvalue W V (reverseOpen F i j)

theorem forward_error (hd : Fintype.card K < Fintype.card (K × R))
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    (hn : ∀ i, n i ≤ N) (hm : ∀ i, m i ≤ M) :
    (∫ X : Pairs (K × R), ∑ t, ∑ i, ∑ j,
      ‖defect0 (F t) (cols ι X.1) (cols ι X.2) i j‖^2 ∂law (K × R)) ≤ mismatch ι N M B := by
  have h := chain_error ι hd hf hb hn hm
  rw [sqSum_integral] at h
  simp only [Fintype.sum_prod_type,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    chain_apply,ev_apply] at h
  exact h

theorem backward_error (hd : Fintype.card K < Fintype.card (K × R))
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    (hn : ∀ i, n i ≤ N) (hm : ∀ i, m i ≤ M) :
    (∫ X : Pairs (K × R), ∑ t, ∑ i, ∑ j,
      ‖defect1 (F t) (cols ι X.1) (cols ι X.2) i j‖^2 ∂law (K × R)) ≤ mismatch ι M N B := by
  have h := forward_error ι hd (F := fun t => exchanged (F t))
    (fun t a b => (hf t a b).exchange_degree)
    (fun Y => by simpa only [exchange_size] using hb Y.swap) hm hn
  refine le_trans (le_of_eq ?_) h
  rw [← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => sum_congr rfl fun t _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [defect0,defect1,amplitude0,amplitude1,exchange_open (hf t),exchange_value,
    exchanged,Prod.fst_swap,Prod.snd_swap]

end QuantumSwitch.Haar
