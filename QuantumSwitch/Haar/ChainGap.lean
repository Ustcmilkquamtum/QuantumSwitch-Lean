import QuantumSwitch.Haar.ChainRead

/-! # Residual bound before averaging the channel norms -/

open Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty K] [Nonempty R] {n m : ℕ} (ι : K ↪ K × R)
    {F : Coeffs K R} {i j : R} {a b p : Cont (K × R)}

theorem chain_gap (hd : Fintype.card K < Fintype.card (K × R))
    (hf : ∀ u v, BiHom n m (F u v))
    (h : Square ι (chain ι F i j) a b p) :
    gap (K × R) K * ‖embedL _ (chain ι F i j - p)‖^2 ≤
      (∑ u, ∑ c, ‖embedL _ (coeffA ι F j u c)‖^2) +
        ∑ c, ∑ v, ‖embedL _ (coeffB ι F i c v)‖^2 := by
  have hg : 0 < gap (K × R) K := sub_pos.mpr (by exact_mod_cast hd)
  refine (mul_le_mul_of_nonneg_left h.loss hg.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · simp_rw [massL_eq]
    refine integrate_gap (massL_int _) (fun u c => massL_int (coeffA ι F j u c)) fun V => ?_
    choose P hP he using fun u c => coeffA_poly ι hf j u c V
    have hu := (h.left V).block_bound ι hd i P hP (fun U => by
      simp only [he]; exact chain_left ι F i j (U,V))
    simp only [he] at hu
    exact hu
  simp_rw [massR_eq]
  refine integrate_gap (massR_int _) (fun c v => massR_int (coeffB ι F i c v)) fun U => ?_
  choose P hP he using fun c v => coeffB_poly ι hf i c v U
  have hu := (h.right U).block_bound ι hd j P hP (fun V => by
    simp only [he]; exact chain_right ι F i j (U,V))
  simp only [he] at hu
  exact hu

def channelCost (F : Coeffs K R) (i j : R) (Y : Pairs (K × R)) : ℝ :=
  (∑ u, ∑ c, ‖coeffA ι F j u c Y‖^2) + ∑ c, ∑ v, ‖coeffB ι F i c v Y‖^2

theorem channelCost_continuous (F : Coeffs K R) (i j : R) :
    Continuous (channelCost ι F i j) := by unfold channelCost; fun_prop

theorem sum_pair_sq {A B : Type} [Fintype A] [Fintype B] {E : Type} [Fintype E]
    [DecidableEq E] [Nonempty E] (G : A → B → Cont E) :
    (∑ x, ∑ y, ‖embedL E (G x y)‖^2) =
      ∫ Y, ∑ x, ∑ y, ‖G x y Y‖^2 ∂law E := by
  have hi (x y) : Integrable (fun Y => ‖G x y Y‖^2) (law E) :=
    pair_integrable ((G x y).continuous.norm.pow 2)
  rw [integral_finsetSum univ (f := fun x Y => ∑ y, ‖G x y Y‖^2)
    (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum univ (f := fun y Y => ‖G x y Y‖^2) (fun y _ => hi x y)]
  exact sum_congr rfl fun y _ => embedL_sq _

theorem channelCost_integral (F : Coeffs K R) (i j : R) :
    (∑ u, ∑ c, ‖embedL _ (coeffA ι F j u c)‖^2) +
        (∑ c, ∑ v, ‖embedL _ (coeffB ι F i c v)‖^2) =
      ∫ Y, channelCost ι F i j Y ∂law (K × R) := by
  rw [sum_pair_sq,sum_pair_sq]
  exact (integral_add (pair_integrable (by fun_prop)) (pair_integrable (by fun_prop))).symm

end QuantumSwitch.Haar
