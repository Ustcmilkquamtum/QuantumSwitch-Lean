import QuantumSwitch.Haar.Twist
import QuantumSwitch.Haar.WaveEstimate
import QuantumSwitch.Haar.Joint

/-!
# A contraction and its unnormalized mixed derivative

Only matrix elements are phased. The test may be chosen *after* all
contributions have been added, keeping their interference intact.
-/

open Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype K] [DecidableEq K] {ι : K ↪ E} {N M n m : ℕ}

abbrev FamilyC (E : Type) [Fintype E] [DecidableEq E] := ℂ → ℂ → Cont E

structure Extracts (ι : K ↪ E) (N M n m : ℕ) (V : FamilyC E) (w : BiPoly E K) : Prop where
  split : Splits ι n m (V 1 1)
  degree : Lowered n m w
  wave : ∀ q, Lowered n m q →
    Wave (Fintype.card E) N M
      (fun z u => bip (ev ι (twist (n-1) (m-1) q z u)) (V z u))
      (bip (ev ι q) (ev ι w))

namespace Extracts
variable {V U : FamilyC E} {p q : BiPoly E K}

theorem zero (ι : K ↪ E) (N M n m : ℕ) : Extracts ι N M n m 0 0 := by
  refine ⟨Splits.zero _ _ _,Lowered.zero _ _,fun q _ => ?_⟩
  simpa using Wave.zero (Fintype.card E) N M

theorem entry (ι : K ↪ E) (hd : Fintype.card K < Fintype.card E)
    (x y : E × K) (hn : n ≤ N) (hm : m ≤ M) (hp : BiHom n m p) :
    Extracts ι N M n m (fun z w => bra ι x y (twist n m p z w)) (mixed x y p) := by
  refine ⟨?_,hp.mixed_degree x y,fun _ hq => wave_pair ι x y hn hm hp hq⟩
  rw [twist_one hp]
  exact Splits.entry ι hd x y hp

theorem add (h : Extracts ι N M n m V p) (k : Extracts ι N M n m U q) :
    Extracts ι N M n m (V+U) (p+q) := by
  refine ⟨h.split.add k.split,h.degree.add k.degree,fun r hr => ?_⟩
  simp only [Pi.add_apply,map_add,bip_add]
  exact (h.wave r hr).add (k.wave r hr)

theorem sum {I : Type} (s : Finset I) {F : I → FamilyC E} {W : I → BiPoly E K}
    (h : ∀ i ∈ s, Extracts ι N M n m (F i) (W i)) :
    Extracts ι N M n m (fun z w => ∑ i ∈ s, F i z w) (∑ i ∈ s, W i) := by
  refine ⟨Splits.sum s (fun i hi => (h i hi).split),
    Lowered.sum s (fun i hi => (h i hi).degree),fun q hq => ?_⟩
  simp only [map_sum,bip_sum]
  exact Wave.sum _ _ _ (fun i hi => (h i hi).wave q hq)

end Extracts

omit [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K] in
theorem Lowered.sub {p q : BiPoly E K} (hp : Lowered n m p) (hq : Lowered n m q) :
    Lowered n m (p-q) := by simpa [sub_eq_add_neg] using hp.add (hq.smul (-1))

def invSquare (E : Type) [Fintype E] := (1 : ℂ) / (Fintype.card E : ℂ)^2

variable {I : Type} [Fintype I]

def sqSum (F : I → Cont E) : ℝ := ∑ i, ‖embedL E (F i)‖ ^ 2

theorem sqSum_nonneg (F : I → Cont E) : 0 ≤ sqSum F := sum_nonneg fun _ _ => sq_nonneg _

theorem bip_family (F G : I → Cont E) :
    ‖∑ i, bip (F i) (G i)‖ ≤ Real.sqrt (sqSum F) * Real.sqrt (sqSum G) :=
  (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_bip_le (F i) (G i)).trans
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))

theorem bip_diagonal (F : I → Cont E) :
    ∑ i, bip (F i) (F i) = (sqSum F : ℂ) := by
  simp only [bip_sq,sqSum,embedL_sq,Complex.ofReal_sum]

theorem close_sqrt {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ C * (Real.sqrt x * Real.sqrt y)) : x ≤ C^2 * y := by
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀]; positivity
  have he := pow_le_pow_left₀ hx h 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy,sq] at he
  exact le_of_mul_le_mul_left (he.trans_eq (by ring)) h₀

end QuantumSwitch.Haar
