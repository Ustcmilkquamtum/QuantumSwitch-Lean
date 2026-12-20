import Accuracy.Score.Integration
import QuantumSwitch.Channels.Words

/-!
# Matrix product rule in Gaussian coordinates

A jet records all entrywise derivatives at a fixed raw point. The
derivatives are with respect to Z, so the scale σ appears exactly once
on the right in the definition. The formula for tensor powers exposes
every insertion, including those in adaptive query histories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
abbrev Raw (I : Type) := I × I → ℂ

structure Jet (x : Raw I) (f : Raw I → Matrix A B ℂ) (d : I → I → Matrix A B ℂ) : Prop where
  smooth : ∀ a b, ContDiff ℝ 1 (fun y => f y a b)
  diff : ∀ i j a b, wir (i,j) (fun y => f y a b) x = σ I * d i j a b

namespace Jet
variable {x : Raw I} {f g : Raw I → Matrix A B ℂ} {d e : I → I → Matrix A B ℂ}
  {h : Raw I → Matrix B C ℂ} {p : I → I → Matrix B C ℂ}
  {k : Raw I → Matrix C D ℂ} {q : I → I → Matrix C D ℂ}

theorem const (x : Raw I) (A : Matrix B C ℂ) :
    Jet x (fun _ => A) (fun _ _ => 0) where
  smooth _ _ := contDiff_const
  diff := by simp

theorem add (hf : Jet x f d) (hg : Jet x g e) :
    Jet x (fun y => f y + g y) (fun i j => d i j + e i j) where
  smooth a b := (hf.smooth a b).add (hg.smooth a b)
  diff i j a b := by
    simp only [Matrix.add_apply]
    rw [wir_add _ ((hf.smooth a b).differentiable (by simp) _)
      ((hg.smooth a b).differentiable (by simp) _), hf.diff, hg.diff, mul_add]

theorem sub (hf : Jet x f d) (hg : Jet x g e) :
    Jet x (fun y => f y - g y) (fun i j => d i j - e i j) where
  smooth a b := (hf.smooth a b).sub (hg.smooth a b)
  diff i j a b := by
    simp only [Matrix.sub_apply]
    rw [wir_sub _ ((hf.smooth a b).differentiable (by simp) _)
      ((hg.smooth a b).differentiable (by simp) _), hf.diff, hg.diff, mul_sub]

theorem smul (z : ℂ) (hf : Jet x f d) :
    Jet x (fun y => z • f y) (fun i j => z • d i j) where
  smooth a b := (contDiff_const (c := z)).mul (hf.smooth a b)
  diff i j a b := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [wir_const_mul _ z ((hf.smooth a b).differentiable (by simp) _), hf.diff, mul_left_comm]

theorem transpose (hf : Jet x f d) :
    Jet x (fun y => (f y)ᵀ) (fun i j => (d i j)ᵀ) where
  smooth a b := hf.smooth b a
  diff i j a b := hf.diff i j b a

theorem mul [Fintype B] (hf : Jet x f d) (hh : Jet x h p) :
    Jet x (fun y => f y * h y) (fun i j => d i j * h x + f x * p i j) where
  smooth a c := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun b _ => (hf.smooth a b).mul (hh.smooth b c)
  diff i j a c := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    rw [wir_sum _ _ (F := fun b y => f y a b * h y b c)
      (fun b _ => ((hf.smooth a b).mul (hh.smooth b c)).differentiable (by simp) _),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [wir_mul _ ((hf.smooth a b).differentiable (by simp) _)
      ((hh.smooth b c).differentiable (by simp) _), hf.diff, hh.diff]
    ring

theorem kron (hf : Jet x f d) (hk : Jet x k q) :
    Jet x (fun y => f y ⊗ₖ k y) (fun i j => d i j ⊗ₖ k x + f x ⊗ₖ q i j) where
  smooth a b := (hf.smooth a.1 b.1).mul (hk.smooth a.2 b.2)
  diff i j a b := by
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
    rw [wir_mul _ ((hf.smooth a.1 b.1).differentiable (by simp) _)
      ((hk.smooth a.2 b.2).differentiable (by simp) _), hf.diff, hk.diff]
    ring

theorem sum {J : Type} (s : Finset J) {F : J → Raw I → Matrix A B ℂ}
    {D : J → I → I → Matrix A B ℂ} (hF : ∀ j ∈ s, Jet x (F j) (D j)) :
    Jet x (fun y => ∑ t ∈ s, F t y) (fun i j => ∑ t ∈ s, D t i j) where
  smooth a b := by
    simp only [Matrix.sum_apply]
    exact ContDiff.sum fun j hj => (hF j hj).smooth a b
  diff i j a b := by
    simp only [Matrix.sum_apply]
    rw [wir_sum _ _ (F := fun t y => F t y a b)
      (fun t ht => ((hF t ht).smooth a b).differentiable (by simp) _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => (hF t ht).diff i j a b

theorem marginal [Fintype B] {F : Raw I → CMatrix (A × B)} {D : I → I → CMatrix (A × B)}
    (hF : Jet x F D) : Jet x (fun y => partialTraceB (F y))
      (fun i j => partialTraceB (D i j)) where
  smooth a b := ContDiff.sum fun t _ => hF.smooth (a,t) (b,t)
  diff i j a b := by
    simp only [partialTraceB]
    rw [wir_sum _ _ (F := fun t y => F y (a,t) (b,t))
      (fun t _ => (hF.smooth (a,t) (b,t)).differentiable (by simp) _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hF.diff i j (a,t) (b,t)

theorem raw (x : Raw I) : Jet x scaled (fun i j => Matrix.single i j 1) where
  smooth i j := (contDiff_const (c := (σ I : ℂ))).mul (contDiff_apply ℝ ℂ (i,j))
  diff i j a b := by
    change wir (i,j) (fun y => (σ I : ℂ) * y (a,b)) x = _
    rw [wir_const_mul _ _ (differentiableAt_apply _ _), wir_apply]
    simp only [Prod.mk.injEq, Matrix.single_apply, eq_comm]

theorem rawAdjoint (x : Raw I) : Jet x (fun y => (scaled y)ᴴ) (fun _ _ => 0) where
  smooth i j := by
    change ContDiff ℝ 1 (fun y => conj (scaled y j i))
    exact Complex.conjCLE.contDiff.comp ((raw x).smooth j i)
  diff i j a b := by
    simp only [scaled, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, array,
      Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [wir_const_mul (f := fun y => conj (y (b,a))) _ _ (Complex.conjCLE.differentiableAt.comp x
      (differentiableAt_apply _ _)), wir_conj_apply]
    simp

end Jet

def site {n : ℕ} (A B : Matrix C D ℂ) (t : Fin n) : Matrix (Words n C) (Words n D) ℂ :=
  Words.tensor (fun u => if u = t then B else A)

def power (n : ℕ) (A : Matrix C D ℂ) : Matrix (Words n C) (Words n D) ℂ :=
  Words.tensor (fun _ => A)

theorem site_entry {n : ℕ} (A B : Matrix C D ℂ) (t : Fin n) (x : Words n C) (y : Words n D) :
    site A B t x y = B (x t) (y t) * ∏ u ∈ Finset.univ.erase t, A (x u) (y u) := by
  rw [site, Words.tensor_entry, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [ite_eq_right (Finset.mem_erase.mp hu).1]

theorem Jet.power {x : Raw I} {f : Raw I → Matrix A B ℂ} {d : I → I → Matrix A B ℂ}
    (hf : Jet x f d) (n : ℕ) : Jet x (fun y => power n (f y))
      (fun i j => ∑ t : Fin n, site (f x) (d i j) t) where
  smooth a b := by
    simp only [Score.power, Words.tensor_entry]
    exact contDiff_prod fun t _ => hf.smooth (a t) (b t)
  diff i j a b := by
    simp only [Score.power, Words.tensor_entry, Matrix.sum_apply, site_entry]
    rw [wir_prod _ _ (F := fun t y => f y (a t) (b t))
      (fun t _ => (hf.smooth (a t) (b t)).differentiable (by simp) _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hf.diff, mul_assoc]

end QuantumSwitch.Accuracy.Score
