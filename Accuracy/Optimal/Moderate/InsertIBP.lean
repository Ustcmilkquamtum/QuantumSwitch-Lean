import Accuracy.Optimal.Moderate.ScalarIBP

/-! # Integrating a coordinate of the second or third matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable [NeZero k]
namespace Experiment

variable (E : Experiment D X Y p ε α) {j : ℕ} {l r : Pair k}

include E in
theorem ratio_small : ‖ratio k α‖ ≤ 1 := by
  rw [ratio,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg E.ha]
  exact (mul_le_of_le_one_left E.ha (inv_le_one_of_one_le₀
    (by exact_mod_cast NeZero.pos k))).trans E.size

theorem product_bound (hP : Charge D P j) (m u : Pair k) (b : Bool) (a : Fin 3)
    (i : Pair k) (x : Draw k) (hx : Good x) :
    ‖linearEntry b a i x * E.sample m u P x‖ ≤ C * ((2*k:ℝ)*roughStep k n ^ j) := by
  rw [norm_mul]
  exact mul_le_mul (hx.linearEntry_le _ _ _) (E.sample_bound hP _ _ hx)
    (norm_nonneg _) (zero_le_one.trans C_ge)

def moment (m u : Pair k) (P : RecordOp k n) (F G : Draw k → ℂ) :=
  pairing E.law F G (E.sample m u P)

theorem moment_flip (m u : Pair k) (P : RecordOp k n) (F G : Draw k → ℂ) :
    E.moment m u P F G = E.moment m u P G F := pairing_flip _ _ _ _

theorem insertV (hP : Charge D P j) (m u i : Pair k) (a : Fin 3) (r : Pair k) :
    Gap (E.moment m u P (linearEntry false 1 i) (linearEntry false a r))
      (ratio k α * ∑ l, E.moment m u (plusA.block X Y l i * P)
        (linearEntry false a r) (linearEntry true 0 l)) (leak k n j) := by
  refine Gap.right (paired_ibp (α := α) E.law false 1 i (linearEntry_smooth false a r)
    (E.sample_smooth m u P) (c := 0) ?_
    (U := fun l => linearEntry true 0 l)
    (H := fun l => E.sample m u (plusA.block X Y l i * P))
    (fun l => (linearEntry_smooth _ _ _).continuous)
    (fun l => (E.sample_smooth _ _ _).continuous) ?_ (E.product_bound hP m u false a r)) ?_
  · intro x
    exact δ_conj_coord _ _ _ _
  · intro x
    exact hitV E.tests.disjoint E.tests.all hP.commutes i x
  · rw [mul_zero,zero_mul,zero_add]
    rfl

theorem insertW (hP : Charge D P j) (m u i l : Pair k) :
    Gap (E.moment m u P (linearEntry false 2 i) (linearEntry true 0 l))
      (ratio k α * ∑ r, E.moment m u (plusB.block X Y i r * P)
        (linearEntry true 0 l) (linearEntry false 0 r)) (leak k n j) := by
  refine Gap.right (paired_ibp (α := α) E.law false 2 i (linearEntry_smooth true 0 l)
    (E.sample_smooth m u P) (c := 0) ?_
    (U := fun r => linearEntry false 0 r)
    (H := fun r => E.sample m u (plusB.block X Y i r * P))
    (fun r => (linearEntry_smooth _ _ _).continuous)
    (fun r => (E.sample_smooth _ _ _).continuous) ?_ (E.product_bound hP m u true 0 l)) ?_
  · intro x
    change δ (fun y => coord y 0 l) x (2,i) = 0
    simp
  · intro x
    exact hitW X hP.commutes i x
  · rw [mul_zero,zero_mul,zero_add]
    rfl

theorem insertWbar (hP : Charge D P j) (m u i r : Pair k) :
    Gap (E.moment m u P (linearEntry true 2 i) (linearEntry false 0 r))
      (ratio k α * ∑ l, E.moment m u (minusB.block X Y l i * P)
        (linearEntry false 0 r) (linearEntry true 0 l)) (leak k n j) := by
  refine Gap.right (paired_ibp (α := α) E.law true 2 i (linearEntry_smooth false 0 r)
    (E.sample_smooth m u P) (c := 0) ?_
    (U := fun l => linearEntry true 0 l)
    (H := fun l => E.sample m u (minusB.block X Y l i * P))
    (fun l => (linearEntry_smooth _ _ _).continuous)
    (fun l => (E.sample_smooth _ _ _).continuous) ?_ (E.product_bound hP m u false 0 r)) ?_
  · intro x
    change δbar (fun y => conj (coord y 0 r)) x (2,i) = 0
    simp
  · intro x
    exact hitWbar X hP.commutes i x
  · rw [mul_zero,zero_mul,zero_add]
    rfl


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
