import Accuracy.Cut.Expansion
import Accuracy.Cut.Sheet

/-!
# Adaptive prefixes in purified path coordinates

An expanded route consists of a fixed classical prefix and a fixed
erasure pattern. The observed memory and erased inputs remain quantum.
The suffix contains the stopped query and the original continuation.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Circuit

variable {T X Y J : Register} {I : Type} [Fintype I] {S : Type} [DecidableEq S]
  {Ω : Finset S}

structure Route (T X Y : Register) where
  stop : Stop T X Y
  path : Path T X (T.tensor stop.R)

namespace Route

def picked (d : Route T X Y) := decide (0 < d.stop.before.len)

def run (d : Route T X Y) (F : Trial T I) (A B : Channel T T) : MatrixMap X Y :=
  (d.stop.suffix A B).map.comp (d.path.operation F)

def before (d : Route T X Y) (F : Trial T I) (P : Matrix X I ℂ) :
    Sheet I (Words d.path.m I) T d.stop.R :=
  sheet fun z => d.path.eval F z * P

theorem before_trace (d : Route T X Y) (F : Trial T I) (P : Matrix X I ℂ) :
    (hidden (d.before F P)).trace = (d.path.operation F (P * Pᴴ)).trace := by
  rw [before, hidden_sheet_trace]
  simp only [Path.operation, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.trace_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem run_trace (d : Route T X Y) (F : Trial T I) (A B : Channel T T)
    (P : Matrix X I ℂ) :
    (d.run F A B (P * Pᴴ)).trace = (hidden (d.before F P)).trace := by
  rw [before_trace, run, LinearMap.comp_apply, (d.stop.suffix A B).tracePreserving]

end Route

variable (a : S → Bool) (c : Circuit (homPorts S T) X Y Ω)

/-- A single family of histories for all finite private alphabets and
all physical channels with an erasure expansion. -/
structure Routes (J : Register) (D : J → Route T X Y) : Prop where
  length : ∀ j, (D j).path.m + (D j).path.q ≤ num a Ω
  full : Consecutive a c → ∀ j, (D j).picked → ∀ A A' B,
    ((D j).stop.suffix A B).map = ((D j).stop.suffix A' B).map
  unique : num (other a) Ω = 1 → ∀ j A B B',
    ((D j).stop.after A B).map = ((D j).stop.after A B').map
  total : ∀ {I : Type} [Fintype I] (F : Trial T I) (A B : Channel T T),
    A.map = F.run → c.run (fill a A B) = ∑ j, (D j).run F A B
  selected : ∀ {I : Type} [Fintype I] (F : Trial T I) (A B : Channel T T),
    A.map = F.run → starts a c A B = ∑ j, if (D j).picked then (D j).run F A B else 0
  count : ∀ {I : Type} [Fintype I] (F : Trial T I) (A : Channel T T), A.map = F.run →
    ∀ b : ℝ, 0 ≤ b → Rare (T := T) F.erased b →
    ∀ P : Matrix X I ℂ, ∑ j, (D j).path.m * (hidden ((D j).before F P)).trace.re ≤
      (num a Ω : ℝ) * b * (P * Pᴴ).trace.re

def route (d : Stop T X Y) (k : d.before.masks) : Route T X Y :=
  ⟨d, d.before.path k⟩

theorem routes_run (d : Stop T X Y) (F : Trial T I) (A B : Channel T T) (hf : A.map = F.run) :
    d.run A B = ∑ k, (route d k).run F A B := by
  rw [Stop.run, hf, Prefix.expand]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, route, Route.run]

theorem routes_count (d : Stop T X Y) (F : Trial T I) (A : Channel T T) (hf : A.map = F.run)
    (P : Matrix X I ℂ) :
    (d.before.mark A.map F.erased (P * Pᴴ)).trace.re =
      ∑ k, (route d k).path.m * (hidden ((route d k).before F P)).trace.re := by
  rw [hf, d.before.count, LinearMap.sum_apply, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Route.before_trace, LinearMap.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp [route]
  exact Or.inl rfl

theorem exists_routes (h : 0 < num (other a) Ω) :
    ∃ J : Register, ∃ D : J → Route T X Y, Routes a c J D := by
  obtain ⟨J,D,hd⟩ := exists_cuts a c h
  refine ⟨Register.of (Σ j : J, (D j).before.masks.basis),
    fun x => route (D x.1) x.2, ?_⟩
  constructor
  · rintro ⟨j,k⟩
    exact ((D j).before.mask_degree k).trans (hd.legal j).le
  · rintro hc ⟨j,k⟩ hp A A' B
    have hh := (hd.legal j).full ((hd.legal j).consecutive hc (of_decide_eq_true hp)) A A' B
    exact congrArg (fun L => LinearMap.comp L ((D j).first B).map) hh
  · rintro hn ⟨j,k⟩
    exact (hd.legal j).unique hn
  · intro I _ F A B hf
    rw [hd.total]
    simp only [Register.of, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => routes_run (D j) F A B hf
  · intro I _ F A B hf
    rw [hd.selected]
    simp only [Register.of, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [routes_run (D j) F A B hf]
    by_cases hn : 0 < (D j).before.len <;> simp [route, Route.picked,hn]
  · intro I _ F A hf b hb he P
    refine le_trans (le_of_eq ?_) (hd.counted A F.erased b hb he _
      (posSemidef_self_mul_conjTranspose P))
    simp only [Register.of, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => (routes_count (D j) F A hf P).symm

end QuantumSwitch.Accuracy.Cut
