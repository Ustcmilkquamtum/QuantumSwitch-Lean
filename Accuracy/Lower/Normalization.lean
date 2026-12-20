import Accuracy.Lower.Labels
import Accuracy.Lower.Dephase

/-!
# Vanishing of the ordered contraction

Use the untilted amplitude on the bra side. With the scalar normalization
removed, the paired unmarked query is still trace preserving for every
complex tilt. The final mark is on an untilted query, where its trace
vanishes even with arbitrary spectator memory. This gives a holomorphic
identity directly.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT Matrix QuantumSwitch.Circuit
open scoped Kronecker

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

def probe (A : S → Bool) (z : ℂ) : Families S := fun s => if A s then tilt z else plain
def ground : Families S := fun _ => plain

omit [DecidableEq S] in
@[simp] theorem probe_zero (A : S → Bool) : probe A 0 = ground := by
  funext s; simp [probe, plain, ground]

theorem tilt_ground_tp (z : ℂ) : MatrixMap.IsTracePreserving (cross (tilt z) plain) := by
  intro ρ
  rw [cross_apply]
  simp [plain, tilt, trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_mark_plain (R : Register) (e : Bool) (ρ : CMatrix (Bit × R)) :
    (cross (memory R (mark e plain)) (memory R plain) ρ).trace = 0 := by
  rw [cross_apply, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : (plain i)ᴴ * mark e plain i = 0 := by
    ext u v
    cases e <;> fin_cases i <;> simp [mark, plain, tilt, Matrix.mul_apply]
  rw [Matrix.trace_mul_cycle]
  simp only [memory, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hz]
  simp

theorem trace_transport {A B C K L : Type} [Fintype K] [Fintype L]
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {F G : K → Matrix C B ℂ} (D : L → Matrix B A ℂ)
    (h : ∀ ρ, (cross F G ρ).trace = 0) (ρ : CMatrix A) :
    (cross (joinK F D) (joinK G D) ρ).trace = 0 := by
  rw [cross_join, LinearMap.comp_apply, h]

namespace Plan

theorem trace_base (t : Plan c) (A : S → Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.base (probe A z)) (t.base ground) ρ).trace = ρ.trace := by
  rw [cross_base]
  apply c.run_tp
  intro s
  unfold probe ground
  split
  · exact tilt_ground_tp z
  · exact tilt_ground_tp 0

theorem trace_once (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.once (other A) e (probe A z)) (t.base ground) ρ).trace = 0 := by
  induction t with
  | finish D U hu => simp [once, base]
  | query s hs R child ih =>
    rw [once, base]
    split
    · rename_i h
      have hA : A s = false := by simpa [other] using h
      have hp : probe A z s = plain := by simp [probe, hA]
      rw [cross_add_left, cross_join, cross_join, LinearMap.add_apply,
        Matrix.trace_add, LinearMap.comp_apply, LinearMap.comp_apply, ih,
        zero_add, child.trace_base, hp]
      exact trace_mark_plain R e ρ
    · rw [cross_join, LinearMap.comp_apply, ih]
  | branch M U hu child ih =>
    rw [once, base, cross_flat, LinearMap.sum_apply, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact trace_transport (U i) (ih i) ρ

theorem trace_twice (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.twice A e (probe A z)) (t.base ground) ρ).trace = 0 := by
  induction t with
  | finish D U hu => simp [twice, base]
  | query s hs R child ih =>
    rw [twice, base]
    split
    · rw [cross_add_left, cross_join, cross_join, LinearMap.add_apply,
        Matrix.trace_add, LinearMap.comp_apply, LinearMap.comp_apply, ih, zero_add]
      exact child.trace_once A e z _
    · rw [cross_join, LinearMap.comp_apply, ih]
  | branch M U hu child ih =>
    rw [twice, base, cross_flat, LinearMap.sum_apply, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact trace_transport (U i) (ih i) ρ

end Plan
end QuantumSwitch.Accuracy.Lower
