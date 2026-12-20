import Paper.Lower.Pattern.Amplitude

/-!
# The matrix-entry product rule for every slot of a comb
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open MvPolynomial
open scoped Kronecker

variable {T X Y H : Register} {n : ℕ} {E K : Type} (σ : Var E K)

theorem product_rule {I J L : Type} [Fintype J]
    (M : Matrix I J (BiPoly E K)) (N : Matrix J L (BiPoly E K)) :
    (M * N).map (pderiv σ) = M.map (pderiv σ) * N + M * N.map (pderiv σ) := by
  ext a b : 2
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.add_apply,map_sum,pderiv_mul,
    Finset.sum_add_distrib]

theorem prepend_rule (U : Matrix (T × H) X ℂ) (M : Mat E K T) :
    (prepend U M).map (pderiv σ) = prepend U (M.map (pderiv σ)) := by
  ext a b : 2
  simp only [prepend, Matrix.mul_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
    map_sum, pderiv_mul, pderiv_C, Matrix.one_apply]
  simp [apply_ite]

theorem update_zero {L : Type} (A : Fin (n+1) → L) (B : L) :
    (fun i : Fin n => update A 0 B i.succ) = (fun i : Fin n => A i.succ) := by
  funext i
  simp

theorem update_tail {L : Type} (A : Fin (n+1) → L) (p : Fin n) (B : L) :
    (fun i : Fin n => update A p.succ B i.succ) =
      update (fun i => A i.succ) p B := by
  funext i
  by_cases hi : i = p <;> simp [hi]

theorem amp_rule (c : Comb T X Y n) (A : Fin n → Mat E K T) (k : c.env) :
    (amp c A k).map (pderiv σ) =
      ∑ p, amp c (update A p ((A p).map (pderiv σ))) k := by
  induction c with
  | finish H D hD =>
    ext i j
    simp [amp]
  | step H U hU t ih =>
    simp only [amp]
    rw [product_rule, prepend_rule, ih, Fin.sum_univ_succ, Matrix.sum_mul, add_comm]
    simp only [update_zero, update_self, update_tail, update_of_ne (Fin.succ_ne_zero _).symm]

theorem amp_positions (c : Comb T X Y n) (A : Fin n → Mat E K T) (k : c.env)
    (S : Finset (Fin n)) (N : Fin n → Mat E K T)
    (h : ∀ p, (A p).map (pderiv σ) = if p ∈ S then N p else 0) :
    (amp c A k).map (pderiv σ) = ∑ p ∈ S, amp c (update A p (N p)) k := by
  rw [amp_rule]
  symm
  refine (Finset.sum_congr rfl (fun p hp => congrArg
    (fun B => amp c (update A p B) k) (show N p = (A p).map (pderiv σ) by rw [h p, ite_eq_left hp]))).trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro p _ hp
  exact amp_zero c _ k (p := p) (by rw [update_self, h, ite_eq_right hp])

end

end QuantumSwitch.Paper.Lower.Pattern
