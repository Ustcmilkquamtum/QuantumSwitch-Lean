import Accuracy.Lower.Frame.Types
import Accuracy.Lower.Frame.Coercive
import QuantumSwitch.Gaussian.Wirtinger
import QuantumSwitch.Gaussian.Tails

/-!
# Three independent circular Gaussian matrices for the moderate prior

Raw coordinates have variance one. The physical polynomial uses
normalized coordinates of variance 1/k, and its two Wirtinger derivatives
are with respect to these normalized coordinates.
-/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

abbrev Axis (k : ℕ) := Fin 3 × Pair k
abbrev Draw (k : ℕ) := Axis k → ℂ

def C : ℝ := 32

theorem C_ge : 1 ≤ C := by norm_num [C]

def scale (k : ℕ) : ℝ := (Real.sqrt k)⁻¹

variable {k : ℕ}

def coord (x : Draw k) (j : Fin 3) (m : Pair k) : ℂ := (scale k : ℂ) * x (j,m)

def entry (x : Draw k) (j : Fin 3) : CMatrix (Fin k) :=
  Matrix.of fun i y => coord x j (i,y)

def Good (x : Draw k) : Prop := ∀ j, ‖entry x j‖ ≤ C

def δ (F : Draw k → ℂ) (x : Draw k) (i : Axis k) : ℂ :=
  (Real.sqrt k : ℂ) * wir i F x

def δbar (F : Draw k → ℂ) (x : Draw k) (i : Axis k) : ℂ :=
  conj (δ (fun y => conj (F y)) x i)

def draw (x : Draw k) (j : Fin 3) : Pair k → ℂ := fun u => x (j,u)

def inside (k : ℕ) : Set (Draw k) :=
  {x | ∀ j, ‖array (draw x j)‖ ≤ 24 * Real.sqrt k}

def core (k : ℕ) : Set (Draw k) :=
  {x | ∀ j, ‖array (draw x j)‖ ≤ 16 * Real.sqrt k}

structure Law (k : ℕ) where
  w : Draw k → ℝ
  regular : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  bounds : ∀ x, w x ∈ Set.Icc 0 1
  support : ∀ x ∈ tsupport w, Good x
  plateau : ∀ x ∈ inside k, w x = 1
  mass : 1/2 ≤ ∫ x, w x ∂standard (Axis k)
  slope : ∀ i x, ‖wir i (fun y => (w y : ℂ)) x‖ ≤ 3 * k

theorem coord_smooth (j : Fin 3) (m : Pair k) :
    ContDiff ℝ 1 (fun x : Draw k => coord x j m) := by
  unfold coord
  fun_prop

theorem coord_continuous (j : Fin 3) (m : Pair k) :
    Continuous (fun x : Draw k => coord x j m) :=
  (coord_smooth _ _).continuous

theorem entry_eq (x : Draw k) (j : Fin 3) : entry x j = (scale k:ℂ) • array (draw x j) := rfl

theorem scale_pos (k : ℕ) [NeZero k] : 0 < scale k := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold scale
  positivity

theorem scale_sq (k : ℕ) : scale k ^ 2 = (k:ℝ)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity)]

theorem coord_norm (x : Draw k) (j : Fin 3) (m : Pair k) : ‖coord x j m‖ ≤ ‖entry x j‖ := by
  have he := (Bound.of_norm (entry x j)) (Pi.single m.2 1)
  have hw : weight (Pi.single m.2 1) = 1 := by
    rw [weight,Finset.sum_eq_single m.2]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hw,mul_one,Matrix.mulVec_single_one] at he
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  exact (Finset.single_le_sum (f:=fun i => ‖entry x j i m.2‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ m.1)).trans he

theorem Good.coord_le {x : Draw k} (h : Good x) (j : Fin 3) (m : Pair k) :
    ‖coord x j m‖ ≤ C := (coord_norm _ _ _).trans (h j)

namespace Law

def normal (p : Law k) := ∫ x, p.w x ∂standard (Axis k)

def mean (p : Law k) (f : Draw k → ℂ) : ℂ :=
  (p.normal:ℂ)⁻¹ * ∫ x, (p.w x:ℂ) * f x ∂standard (Axis k)

end Law
end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
