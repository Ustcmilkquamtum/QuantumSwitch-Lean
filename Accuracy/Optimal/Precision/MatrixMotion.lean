import Accuracy.Optimal.Precision.FilmAction

/-!
# Entrywise differentiation of matrix actions
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

namespace World

variable [NeZero k]

def Revolves {X Y : Type} (l : Label K) (c d : Bit) (p : Pair k)
    (M N T : World k K → Matrix Y X ℂ) : Prop :=
  ∀ i j, Motion l c d p (fun w => M w i j) (fun w => N w i j) (fun w => T w i j)

namespace Revolves

variable {X Y Z : Type} {l : Label K} {c d : Bit} {p : Pair k}
    {M N T : World k K → Matrix Y X ℂ}

theorem value (h : Revolves l c d p M N T) (i : Y) (j : X) :
    Continuous (fun w => M w i j) := (h i j).value

theorem forward (h : Revolves l c d p M N T) (i : Y) (j : X) :
    Continuous (fun w => N w i j) := (h i j).forward

theorem reverse (h : Revolves l c d p M N T) (i : Y) (j : X) :
    Continuous (fun w => T w i j) := (h i j).reverse

theorem congr (h : Revolves l c d p M N T)
    {A B : World k K → Matrix Y X ℂ}
    (ha : ∀ w, N w = A w) (hb : ∀ w, T w = B w) : Revolves l c d p M A B := by
  rwa [← funext ha,← funext hb]

theorem const (l : Label K) (c d : Bit) (p : Pair k) (U : Matrix Y X ℂ) :
    Revolves l c d p (fun _ => U) 0 0 := fun _ _ => Motion.const _ _ _ _ _

theorem add (h : Revolves l c d p M N T)
    {A B C : World k K → Matrix Y X ℂ} (g : Revolves l c d p A B C) :
    Revolves l c d p (M+A) (N+B) (T+C) :=
  fun i j => (h i j).add (g i j)

theorem adjoint (h : Revolves l c d p M N T) :
    Revolves l c d p (fun w => (M w)ᴴ) (fun w => -(T w)ᴴ) (fun w => -(N w)ᴴ) :=
  fun i j => (h j i).conj

theorem mul [Fintype X] (h : Revolves l c d p M N T)
    {A B C : World k K → Matrix X Z ℂ} (g : Revolves l c d p A B C) :
    Revolves l c d p (fun w => M w * A w)
      (fun w => N w * A w + M w * B w)
      (fun w => T w * A w + M w * C w) := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact Motion.sum _ fun a _ => (h i a).mul (g a j)

theorem tensor (h : Revolves l c d p M N T) (D : CMatrix Z) :
    Revolves l c d p (fun w => M w ⊗ₖ D) (fun w => N w ⊗ₖ D)
      (fun w => T w ⊗ₖ D) :=
  fun i j => (h i.1 j.1).mul_const (D i.2 j.2)

end Revolves
end World

namespace Film

open World

variable {X Y : Type} [Fintype X] [Fintype Y] [NeZero k]
  {l : Label K} {c d : Bit} {p : Pair k}

def Moves (l : Label K) (c d : Bit) (p : Pair k) (x y z : Film k K X) : Prop :=
  ∀ i, Motion l c d p (fun w => x w i) (fun w => y w i) (fun w => z w i)

namespace Moves

variable {x y z a b f : Film k K X}

omit [Fintype X] in
theorem swap (h : Moves l c d p x y z) : Moves l d c p.swap x z y :=
  fun i => (h i).swap

omit [Fintype Y] in
theorem act (h : Moves l c d p x y z) (A : Matrix Y X ℂ) :
    Moves l c d p (Film.act A x) (Film.act A y) (Film.act A z) :=
  fun i => Motion.sum _ fun j _ => (h j).const_mul (A i j)

omit [Fintype Y] in
theorem apply (h : Moves l c d p x y z)
    {M N T : World k K → Matrix Y X ℂ} (g : Revolves l c d p M N T) :
    Moves l c d p (Film.apply M g.value x)
      (Film.apply N g.forward x + Film.apply M g.value y)
      (Film.apply T g.reverse x + Film.apply M g.value z) := by
  intro i
  simp only [ContinuousMap.add_apply,Pi.add_apply,apply_at,Matrix.mulVec,dotProduct,
    ← Finset.sum_add_distrib]
  exact Motion.sum _ fun j _ => (g i j).mul (h j)

theorem adjoint (h : Moves l c d p x y z) (g : Moves l c d p a b f) :
    x.duet b = z.duet a := by
  unfold duet overlap
  have hi (u v : Film k K X) (i : X) :
      Integrable (fun w => conj (u w i) * v w i) (law k K) :=
    ((u.coord i).star.mul (v.coord i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi x b i),
    integral_finsetSum _ (fun i _ => hi z a i)]
  exact Finset.sum_congr rfl fun i _ => (h i).adjoint (g i)

end Moves
end Film

end QuantumSwitch.Accuracy.Optimal.Precision
