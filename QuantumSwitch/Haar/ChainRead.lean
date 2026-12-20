import QuantumSwitch.Haar.Chain

/-! # The two coefficient arrays left by partial contraction -/

open Finset Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty K] [Nonempty R] {n m : ℕ}
    (ι : K ↪ K × R) {F : Coeffs K R}

theorem Projects.block_bound {f g : Func (K × R)} (h : Projects ι f g)
    (hd : Fintype.card K < Fintype.card (K × R)) (i : R)
    (P : K → K → Poly (K × R) K) (hp : ∀ u c, (P u c).IsHomogeneous n)
    (he : ∀ U, f U = ∑ u, ∑ c, conj (U.val (c,i) (ι u)) * evaluate ι (P u c) U) :
    gap (K × R) K * mass (f-g) ≤ ∑ u, ∑ c, mass (evaluate ι (P u c)) := by
  let Q := fun (u : K) (x : K × R) => if x.2 = i then P u x.1 else 0
  have hq (u x) : (Q u x).IsHomogeneous n := by
    unfold Q
    split
    · exact hp _ _
    exact isHomogeneous_zero ..
  have hx : f = contraction ι Q := by
    funext U
    simp [he,contraction,Fintype.sum_prod_type,Q,evaluate,apply_ite]
  refine (h.estimate hd hq hx).trans_eq ?_
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [Q]
  intro r _ hri
  simp [Q,hri,mass,evaluate]

def coeffA (F : Coeffs K R) (j : R) (a c : K) : Cont (K × R) :=
  ∑ b, star (ev ι (X (.inr ((b,j),c)))) * ev ι (F a b)

def coeffB (F : Coeffs K R) (i : R) (c b : K) : Cont (K × R) :=
  ∑ a, star (ev ι (X (.inl ((c,i),a)))) * ev ι (F a b)

theorem coeffA_apply (F : Coeffs K R) (j : R) (a c : K) (Y : Pairs (K × R)) :
    coeffA ι F j a c Y = ∑ b, conj (Y.2.val (b,j) (ι c)) * ev ι (F a b) Y := by
  simp only [coeffA,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.star_apply,ev_apply,bvalue_right]
  rfl

theorem coeffB_apply (F : Coeffs K R) (i : R) (c b : K) (Y : Pairs (K × R)) :
    coeffB ι F i c b Y = ∑ a, conj (Y.1.val (c,i) (ι a)) * ev ι (F a b) Y := by
  simp only [coeffB,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    ContinuousMap.star_apply,ev_apply,bvalue_left]
  rfl

theorem chain_left (F : Coeffs K R) (i j : R) (Y : Pairs (K × R)) :
    chain ι F i j Y = ∑ a, ∑ c, conj (Y.1.val (c,i) (ι a)) * coeffA ι F j a c Y := by
  simp only [chain_apply,coeffA_apply,mul_sum,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

theorem chain_right (F : Coeffs K R) (i j : R) (Y : Pairs (K × R)) :
    chain ι F i j Y = ∑ c, ∑ b, conj (Y.2.val (b,j) (ι c)) * coeffB ι F i c b Y := by
  simp only [chain_apply,coeffB_apply,mul_sum,mul_assoc,mul_left_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem coeffA_poly (hf : ∀ a b, BiHom n m (F a b)) (j : R) (a c : K) (V : Frame (K × R)) :
    ∃ p : Poly (K × R) K, p.IsHomogeneous n ∧
      evaluate ι p = (fun U => coeffA ι F j a c (U,V)) := by
  refine ⟨∑ b, conj (V.val (b,j) (ι c)) • fixR (cols ι V) (F a b),?_,?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun b _ => homogeneous_smul ((hf a b).fixR_hom _) _)
  funext U
  simp only [evaluate,map_sum,map_smul,smul_eq_mul,value_fixR,coeffA_apply,ev_apply]

theorem coeffB_poly (hf : ∀ a b, BiHom n m (F a b)) (i : R) (c b : K) (U : Frame (K × R)) :
    ∃ p : Poly (K × R) K, p.IsHomogeneous m ∧
      evaluate ι p = (fun V => coeffB ι F i c b (U,V)) := by
  refine ⟨∑ a, conj (U.val (c,i) (ι a)) • fixL (cols ι U) (F a b),?_,?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun a _ => homogeneous_smul ((hf a b).fixL_hom _) _)
  funext V
  simp only [evaluate,map_sum,map_smul,smul_eq_mul,value_fixL,coeffB_apply,ev_apply]

end QuantumSwitch.Haar
