import Accuracy.Allocation.Physical.Boost
import QuantumSwitch.Circuits.Comb

/-!
# A purified path with a fixed erasure pattern

Each record is either a no-erasure event counted by q, or an erasure
whose private letter remains quantum. The fixed array W describes the
path before the private factors are applied.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker

structure Tape (I : Type) (X Y : Register) where
  q : ℕ
  m : ℕ
  W : Words m (Letter I) → Matrix Y X ℂ

variable {A : Type} [Fintype A] {n : ℕ}

def prepend (a : A) (u : Words n A) : Words (n+1) A := Fin.cons a u

omit [Fintype A] in
@[simp] theorem prepend_zero (a : A) (u : Words n A) : prepend a u 0 = a := by
  simp [prepend]

omit [Fintype A] in
@[simp] theorem prepend_succ (a : A) (u : Words n A) (i : Fin n) : prepend a u i.succ = u i := by
  simp [prepend]

theorem sum_prepend {R : Type} [AddCommMonoid R] (f : Words (n+1) A → R) :
    (∑ w, f w) = ∑ a, ∑ u, f (prepend a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp f,Fintype.sum_prod_type]
  rfl

omit [Fintype A] in
theorem power_prepend (U : CMatrix A) (a b : A) (w v : Words n A) :
    power (n+1) U (prepend a w) (prepend b v) = U a b * power n U w v := by
  simp [power_entry,Fin.prod_univ_succ]

namespace Tape

variable {I : Type} [Fintype I] {T X Y R D : Register}

abbrev letters (P : Tape I X Y) := Words P.m (Letter I)
def len (P : Tape I X Y) := P.q + P.m

abbrev pure (V : Matrix Y X ℂ) : Tape I X Y := ⟨0,0,fun _ => V⟩

abbrev pre (P : Tape I D Y) (K : Matrix D X ℂ) (n : ℕ) : Tape I X Y :=
  ⟨P.q+n, P.m, fun w => P.W w * K⟩

abbrev burst (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ) :
    Tape I (T.tensor R) Y :=
  ⟨P.q, P.m+1, fun w => P.W (fun i => w i.succ) *
    (base C p (w 0) ⊗ₖ (1 : CMatrix R))⟩

def amp (P : Tape I X Y) (U : CMatrix (Letter I)) (s t : ℝ)
    (w : P.letters) : Matrix Y X ℂ :=
  ((s:ℂ)^P.q * (t:ℂ)^P.m) • (∑ v : P.letters, power P.m U w v • P.W v)

theorem amp_one (P : Tape I X Y) (U : CMatrix (Letter I)) (w : P.letters) :
    P.amp U 1 1 w = ∑ v : P.letters, power P.m U w v • P.W v := by simp [amp]

theorem amp_pure (V : Matrix Y X ℂ) (U : CMatrix (Letter I)) (s t : ℝ)
    (w : (pure V : Tape I X Y).letters) :
    (pure V : Tape I X Y).amp U s t w = V := by
  change ((s:ℂ)^0 * (t:ℂ)^0) • (∑ v : Words 0 (Letter I), power 0 U w v • V) = V
  change Words 0 (Letter I) at w
  have he (v : Words 0 (Letter I)) : power 0 U w v = 1 := by
    rw [power_entry]
    simp
  simp [he]

theorem amp_pre (P : Tape I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (U : CMatrix (Letter I)) (s t : ℝ) (w : P.letters) :
    (P.pre K n).amp U s t w = P.amp U s t w * ((s:ℂ)^n • K) := by
  simp only [amp,pre,pow_add,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.sum_mul]
  rw [show ((s:ℂ)^P.q * s^n) * (t:ℂ)^P.m = (s:ℂ)^n * ((s:ℂ)^P.q * t^P.m) by ring]

theorem kr_sum {F : Type} [Fintype F] (A : F → CMatrix T) (B : CMatrix R) :
    (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
  ext
  simp [Matrix.sum_apply,Finset.sum_mul]

theorem amp_burst (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (U : CMatrix (Letter I)) (s t : ℝ) (a : Letter I) (w : P.letters) :
    (P.burst C p).amp U s t (prepend a w) =
      P.amp U s t w * (((t:ℂ) • emit C p U a) ⊗ₖ (1 : CMatrix R)) := by
  unfold amp
  change _ • (∑ v : Words (P.m+1) (Letter I),
    power (P.m+1) U (prepend a w) v • (P.burst C p).W v) = _
  rw [sum_prepend]
  simp only [power_prepend,prepend_succ,prepend_zero,pow_succ,
    emit, Finset.smul_sum,smul_smul]
  rw [kr_sum (T := T) (R := R)]
  simp only [Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.smul_mul,Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  ring

end Tape
end QuantumSwitch.Accuracy.Allocation.Physical
