import Accuracy.Optimal.Moderate.Collapse

/-!
# The resolved pair at an arbitrary physical position

Only membership in the space of histories ending before this position is
needed.  The inputs can differ and can be postselected by operations on
any earlier private registers.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  {s : Fin n} {u v : State C} {G : Geometry k} {V : Basis k}

def resolve (C : Comb (Wire k) X Y n) (s : Fin n) (G : Geometry k) (d : Bit) (x : Pair k) :=
  recordOp C (Fin k) s (collapse G d x)

theorem resolve_overlap (hp : 0 ≤ p) (hb : b.family s = query G.L p V)
    (hu : u ∈ sector C (Fin k) (b.before s.val)) (hv : v ∈ sector C (Fin k) (b.before s.val))
    (d : Bit) (x y i j z : Fin k) :
    overlap (resolve C s G d (x,i) u) (resolve C s G d (y,j) v) =
      if i = j then overlap (resolve C s G d (x,z) u) (resolve C s G d (y,z) v) else 0 := by
  obtain ⟨L,_,hL,_⟩ := slot_values hu hv
  simp only [resolve,hL,hb,collapse_gram]
  by_cases he : i = j
  · rw [ite_eq_left he]
    congr 1
    ext a b
    simp [exposed_pair hp,he]
  · rw [ite_eq_right he]
    suffices (exposed p V d (x,i))ᴴ * exposed p V d (y,j) = 0 by rw [this,map_zero]
    ext a b
    simp [exposed_pair hp,he]

theorem resolve_sum (hp : 0 ≤ p) (hb : b.family s = query G.L p V)
    (hu : u ∈ sector C (Fin k) (b.before s.val)) (d : Bit) :
    ∑ x : Pair k, weight (resolve C s G d x u) ≤ rate p d * weight u := by
  obtain ⟨L,h1,hL,hP⟩ := slot_values hu hu
  have he :
      ((∑ x : Pair k, weight (resolve C s G d x u) : ℝ) : ℂ) =
        (rate p d : ℂ) * L (stageProj k d) := by
    rw [Complex.ofReal_sum]
    simp only [← overlap_self,resolve,hL,hb,collapse_gram,← map_sum,exposed_sum hp,
      map_smul,smul_eq_mul]
  have hn := hP rfl (1 - stageProj k d)
  rw [stage_proj_complement,map_sub,h1,overlap_self,Complex.sub_re,Complex.ofReal_re] at hn
  have hw := congrArg Complex.re he
  rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hw
  exact hw.le.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hn) (rate_nonneg hp d))


end QuantumSwitch.Accuracy.Optimal.Moderate
