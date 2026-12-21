import Accuracy.Optimal.Sectors.Charges
import Accuracy.Optimal.Sectors.Spectral
import Accuracy.Optimal.Moments.Shaded

/-! # The count is the scalar generator of the selected tensor factors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

/-- Division by the linear factor is harmless on a finite spectrum. -/
theorem left_cfc {M D : CMatrix H} (h : M.IsHermitian)
    (hd : D * M = t • D) (f : ℝ → ℝ) :
    D * cfc f M = f t • D := by
  let g := fun x => (f x - f t) / (x-t)
  have he : f = fun x => f t + (id x - t) * g x := by
    funext x
    by_cases hx : x = t
    · subst x; simp
    dsimp [g]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hx)]
    abel
  conv_lhs => rw [he]
  rw [cfc_const_add _ _ _ (high_cont _ _) h.isSelfAdjoint,
    cfc_mul _ _ _ (high_cont _ _) (high_cont _ _),
    cfc_sub _ _ _ (high_cont _ _) (high_cont _ _),cfc_id ℝ M h.isSelfAdjoint,
    cfc_const t M h.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_sub,hd,
    Matrix.mul_smul,Matrix.mul_one,sub_self,Matrix.zero_mul,add_zero]

theorem cfc_read {I : Type} [Fintype I] {M : CMatrix H} (h : M.IsHermitian)
    (w : I → ℝ) (D : I → CMatrix H) (hd : ∀ i, D i * M = w i • D i)
    (hi : ∑ i, D i = 1) (f : ℝ → ℝ) :
    cfc f M = ∑ i, f (w i) • D i := by
  rw [← Matrix.one_mul (cfc _ _),← hi,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => left_cfc h (hd i) f

theorem collective_identity (H : Type) [DecidableEq H] (n : ℕ) :
    collectiveOp n (1 : CMatrix H) = (n:ℝ) • (1 : CMatrix (Words n H)) := by
  have he (s : Fin n) : atSite s (1 : CMatrix H) = 1 := by
    simp only [atSite,ite_self]
    exact power_one
  rw [collectiveOp]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

variable (u : Axes k) (s : Finset (Fin n))

theorem count_piece :
    (u.cut s)ᴴ * u.cut s * occupation (u.rep n) =
      (s.card:ℝ) • ((u.cut s)ᴴ * u.cut s) := by
  have hi := (u.rep n).intertwine (S := (homogeneous (Data k) s.card).right (Axes.Other k s))
    (u.cut s) (u.cut_rep s) 1
  change u.cut s * occupation (u.rep n) =
    (collectiveOp s.card (1 : CMatrix (Data k)) ⊗ₖ (1 : CMatrix (Axes.Other k s))) * u.cut s at hi
  rw [collective_identity,Matrix.smul_kronecker,Matrix.one_kronecker_one,
    Matrix.smul_mul,Matrix.one_mul] at hi
  rw [Matrix.mul_assoc,hi,Matrix.mul_smul]

theorem count_total (n : ℕ) :
    ∑ s : Finset (Fin n), (u.cut s)ᴴ * u.cut s = 1 := by
  simpa [show u.select + (1-u.select) = 1 by abel,power_one] using u.cut_total n 1

theorem count_self (R : WordAct (Data k) H) : (occupation R).IsHermitian := by
  show (R.gen 1)ᴴ = R.gen 1
  rw [WordAct.gen_adj,Matrix.conjTranspose_one]

theorem count_exp (n : ℕ) (t : ℝ) :
    cfc (fun x : ℝ => Real.exp (t*x)) (occupation (u.rep n)) = u.shade n t := by
  rw [cfc_read (count_self _) (fun s : Finset (Fin n) => (s.card:ℝ))
    (fun s => (u.cut s)ᴴ * u.cut s) (count_piece u) (count_total u n),
    u.shade_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm,Real.exp_nat_mul]

end QuantumSwitch.Accuracy.Optimal.Sectors
