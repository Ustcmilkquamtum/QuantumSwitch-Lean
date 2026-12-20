import Accuracy.Lower.Frame.Marked
import Accuracy.Lower.Frame.Types

/-!
# Product rule for the output of a purified fixed schedule

A derivative on the physical output frame differentiates exactly one
oracle occurrence in each summand. The memory isometries and all
individual outcome amplitudes are retained in the identity.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped Kronecker Matrix.Norms.L2Operator

variable {T X Y : Register} {n : ℕ}
  {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {i j : E}

private theorem amp_step_deriv (R : Register) (U : Matrix (T × R) X ℂ)
    {A D H : Haar.Frame E → CMatrix T}
    (hA : ∀ x y, Haar.HasD i j (fun V => A V x y) (fun V => D V x y) (fun V => H V x y))
    (p : T × R) (x : X) :
    Haar.HasD i j (fun V => ((A V ⊗ₖ (1 : CMatrix R)) * U) p x)
      (fun V => ((D V ⊗ₖ (1 : CMatrix R)) * U) p x)
      (fun V => ((H V ⊗ₖ (1 : CMatrix R)) * U) p x) := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
  exact Haar.HasD.sum Finset.univ fun q _ => ((hA p.1 q.1).mul_const _).mul_const _

private theorem amp_step_sum (R : Register) (U : Matrix (T × R) X ℂ) (c : Comb T (T.tensor R) Y n)
    (A D : Fin (n+1) → CMatrix T) (a : c.env) (y : Y) (x : X) :
    (∑ p, ((∑ s, c.amp (update (fun t => A t.succ) s (D s.succ)) a y p) *
        ((A 0 ⊗ₖ (1 : CMatrix R)) * U) p x +
      c.amp (fun t => A t.succ) a y p * ((D 0 ⊗ₖ (1 : CMatrix R)) * U) p x)) =
      ∑ s, (c.amp (fun t => update A s (D s) t.succ) a *
        ((update A s (D s) 0 ⊗ₖ (1 : CMatrix R)) * U)) y x := by
  have e₀ : (fun t : Fin n => update A 0 (D 0) t.succ) = fun t => A t.succ := by
    funext t
    exact update_of_ne (Fin.succ_ne_zero _) _ _
  have e₁ (s : Fin n) : (fun t : Fin n => update A s.succ (D s.succ) t.succ) =
      update (fun t => A t.succ) s (D s.succ) := by
    funext t
    by_cases h : t = s <;> simp [h]
  rw [Finset.sum_add_distrib, add_comm]
  conv => rhs; rw [Fin.sum_univ_succ]
  simp only [e₀, e₁, update_self, update_of_ne (Ne.symm (Fin.succ_ne_zero _)),
    Matrix.mul_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

theorem amp_deriv (C : Comb T X Y n)
    (A D H : Fin n → Haar.Frame E → CMatrix T)
    (hA : ∀ t x y, Haar.HasD i j (fun V => A t V x y)
      (fun V => D t V x y) (fun V => H t V x y))
    (a : C.env) (y : Y) (x : X) :
    Haar.HasD i j (fun V => C.amp (fun t => A t V) a y x)
      (fun V => ∑ s, C.amp (update (fun t => A t V) s (D s V)) a y x)
      (fun V => ∑ s, C.amp (update (fun t => A t V) s (H s V)) a y x) := by
  induction C with
  | finish _ _ _ =>
    simp only [Comb.amp, Finset.univ_eq_empty, Finset.sum_empty]
    exact Haar.HasD.const i j _
  | @step X Y n R U hu C ih =>
    have he := Haar.HasD.sum (Finset.univ (α := T × R)) fun p _ =>
      (ih (fun t => A t.succ) (fun t => D t.succ) (fun t => H t.succ)
        (fun t => hA t.succ) a y p).mul (amp_step_deriv R U (hA 0) p x)
    apply he.congr
    · intro V
      exact amp_step_sum R U C (fun t => A t V) (fun t => D t V) a y x
    · intro V
      exact amp_step_sum R U C (fun t => A t V) (fun t => H t V) a y x

variable {F R : Type} [DecidableEq R]

theorem atom_deriv (C : Comb T X Y n)
    (A D H : Fin n → Haar.Frame E → F → CMatrix T)
    (hA : ∀ t e x y, Haar.HasD i j (fun V => A t V e x y)
      (fun V => D t V e x y) (fun V => H t V e x y))
    (r : R) (x : X) (z : Space C F R) :
    Haar.HasD i j (fun V => atom C (fun t => A t V) r x z)
      (fun V => ∑ s, atom C (update (fun t => A t V) s (D s V)) r x z)
      (fun V => ∑ s, atom C (update (fun t => A t V) s (H s V)) r x z) := by
  have he (V : Haar.Frame E) (s : Fin n) (M : F → CMatrix T) :
      (fun t => update (fun t => A t V) s M t (z.2.1 t)) =
      update (fun t => A t V (z.2.1 t)) s (M (z.2.1 s)) := by
    funext t
    by_cases h : t = s <;> simp [h]
  by_cases hr : r = z.1
  · simp only [atom, ite_eq_left hr, lines, he]
    exact amp_deriv C (fun t V => A t V (z.2.1 t)) (fun t V => D t V (z.2.1 t))
      (fun t V => H t V (z.2.1 t)) (fun t => hA t (z.2.1 t)) _ _ _
  · simp only [atom, ite_eq_right hr, Finset.sum_const_zero]
    exact Haar.HasD.const _ _ _

end QuantumSwitch.Accuracy.Lower.Frame
