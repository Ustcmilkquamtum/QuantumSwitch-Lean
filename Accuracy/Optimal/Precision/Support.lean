import Accuracy.Optimal.Precision.Smooth

/-!
# Realization and size of every physical link metric
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory

namespace Prior

variable {z : ℝ}

def size (k : ℕ) (z : ℝ) : ℝ := z / (32 * k)

def matrix (z : ℝ) (x : Point k) := (size k z : ℂ) • Gaussian.array x

def permute (p : Equiv.Perm (Fin 4)) (A : CMatrix (Pair k)) :=
  Gaussian.array (vector A ∘ shuffle k p)

structure Allowed (O : Angles k K) (z : ℝ) (G : Geometry k) : Prop where
  raw : Bound (z^2) (metric G)
  all : ∀ (a : Tag K) p, Bound (z^2) (permute p (linkMetric G O a))

variable [NeZero k]

theorem size_pos (k : ℕ) [NeZero k] (hz : 0 < z) : 0 < size k z := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  unfold size
  positivity

theorem scaled {x : Point k} (hx : ‖Gaussian.array x‖ ≤ 32*k) (hz : 0 < z) :
    Bound (z^2) (matrix z x) := by
  apply (Bound.of_norm _).mono
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [matrix,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (size_pos k hz)]
  refine (mul_le_mul_of_nonneg_left hx (size_pos k hz).le).trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  unfold size
  field_simp

set_option maxHeartbeats 900000 in
theorem physical {O : Angles k K} (hz : 0 < z) (hz' : z ≤ 1/2)
    {x : Point k} (hx : x ∈ region O (32*k)) :
    ∃ G : Geometry k, metric G = matrix z x ∧ Allowed O z G := by
  have he : Bound (z^2) (matrix z x) := scaled (hx none) hz
  obtain ⟨G,hG⟩ := realise (Z := reshuffle (matrix z x))
    (by change Bound ((1/2:ℝ)^2) (matrix z x); exact he.mono (pow_le_pow_left₀ hz.le hz' 2))
  have hm : metric G = matrix z x := by
    change reshuffle G.Z = _
    rw [hG]
    rfl
  refine ⟨G,hm,⟨by rw [hm]; exact he,?_⟩⟩
  intro a p
  rw [linkMetric,hm,matrix,Matrix.mul_smul,Matrix.smul_mul]
  change Bound (z^2) (matrix z (grid O (some (a,p)) x))
  exact scaled (hx (some (a,p))) hz

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
