import QuantumSwitch.Haar.ChannelCost

/-! # The sum of the two residual costs over the entire pattern family -/

open QIT Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {K R I : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty K] [Nonempty R] [Fintype I] (ι : K ↪ K × R)
    {F : I → Coeffs K R} {B C : ℝ}

omit [Nonempty K] [Nonempty R] in
theorem blockCost_continuous : Continuous (fun V => blockCost (cols ι V)) := by
  unfold blockCost
  refine continuous_finsetSum _ fun i _ => Continuous.pow (Continuous.norm ?_) _
  exact continuous_matrix (fun x y => continuous_subtype_val.matrix_elem (x,i) (ι y))

def meanBlock (ι : K ↪ K × R) : ℝ :=
  ∫ V, blockCost (cols ι V) ∂unitaryHaarMeasure

def costBy (F : I → Coeffs K R) (t : I × R × R) (X : Pairs (K × R)) :=
  channelCost ι (F t.1) t.2.1 t.2.2 X

theorem costBy_bound (Y : Pairs (K × R)) (hb : ∑ t, sizeAt ι (F t) Y ≤ B) :
    ∑ t, costBy ι F t Y ≤ (Fintype.card R:ℝ) * (blockCost (cols ι Y.2) + 1) * B := by
  simp only [costBy,Fintype.sum_prod_type]
  refine (sum_le_sum fun t _ => channelCost_bound ι (F t) Y).trans ?_
  rw [← mul_sum]
  have := blockCost_nonneg (cols ι Y.2)
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem costBy_mean (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B) :
    (∑ t, ∫ Y, costBy ι F t Y ∂law (K × R)) ≤
      (Fintype.card R:ℝ) * (meanBlock ι + 1) * B := by
  have hi (t) : Integrable (costBy ι F t) (law (K × R)) :=
    pair_integrable (channelCost_continuous ι _ _ _)
  have hC : Integrable (fun Y : Pairs (K × R) => blockCost (cols ι Y.2)) (law (K × R)) :=
    pair_integrable ((blockCost_continuous ι).comp continuous_snd)
  rw [← integral_finsetSum univ (fun t _ => hi t)]
  refine (integral_mono (integrable_finsetSum _ (fun t _ => hi t))
    (((hC.add (integrable_const (1:ℝ))).const_mul (Fintype.card R:ℝ)).mul_const B)
    (fun Y => costBy_bound ι Y (hb Y))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_mul_const,integral_const_mul,integral_add hC (integrable_const _),
    integral_fun_snd (fun V => blockCost (cols ι V))]
  simp [meanBlock]

variable {n m : I → ℕ}

theorem chain_residual (hd : Fintype.card K < Fintype.card (K × R))
    (hf : ∀ t a b, BiHom (n t) (m t) (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ B)
    {a b p : I × R × R → Cont (K × R)}
    (hs : ∀ t, Square ι (chain ι (F t.1) t.2.1 t.2.2) (a t) (b t) (p t)) :
    sqSum (fun t => chain ι (F t.1) t.2.1 t.2.2 - p t) ≤
      Fintype.card R * (meanBlock ι + 1) * B / gap (K × R) K := by
  have hg : 0 < gap (K × R) K := sub_pos.mpr (by exact_mod_cast hd)
  rw [le_div_iff₀ hg,mul_comm,sqSum,mul_sum]
  refine le_trans (sum_le_sum fun t _ => ?_) (costBy_mean ι hb)
  exact (chain_gap ι hd (hf t.1) (hs t)).trans_eq
    (channelCost_integral ι (F t.1) t.2.1 t.2.2)

end QuantumSwitch.Haar
