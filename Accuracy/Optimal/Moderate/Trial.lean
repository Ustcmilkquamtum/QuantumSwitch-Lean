import Accuracy.Optimal.Moderate.InsertTotal
import Accuracy.Optimal.Moderate.Placing

/-!
# A physical test with specified labels and retirement levels

Every quantity is pointwise in the two answer frames. Only the geometry
determines the private measurements. The two events select physical
successes of the corresponding stage.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

open Flow

structure Trial (M : Machine k n) [NeZero k] where
  place : Placing k n
  event : Bit → M.Event
  tags : ∀ s d, Announces (event d) s d
  height : Bit → ℕ
  height_ge : ∀ d, k ≤ height d
  start : ∀ (C : Protocol k n) (v : State C) (d : Bit),
    Cost (finish M C place.D) (event d) (height d) (Flow.base M v) (weight v)

namespace Thresholds

variable [NeZero k]

def trial (R : Thresholds k) (P : Placing k n) (t : Fin n) : Trial (R.instrument n) where
  place := P
  event := R.pick n .pass
  tags _ d z f j := R.mark_tag .pass d z f j
  height := R.height
  height_ge := R.height_ge
  start C v d := by
    intro w hw
    rw [Ensemble.split_weight]
    exact R.directional P.D le_rfl d t hw v

end Thresholds

namespace Trial

variable [NeZero k] (T : Trial M)

abbrev p := T.place.p
abbrev D := T.place.D
abbrev b := T.place.filling
abbrev final (C : Protocol k n) := finish M C T.D
abbrev score (F : Flow M C) := magnitude T.D F
abbrev earlier (s : Fin n) (F : Flow M C) := Early T.D T.b s F
abbrev pulse (s : Fin n) (F : Flow M C) := Pulse T.D T.b s F
abbrev risk (d : Bit) (F : Flow M C) (a : ℝ) :=
  Cost (T.final C) (T.event d) (T.height d) F a
abbrev head (t : Fin n) : Module.End ℂ (Flow M C) := firstBell (T.event 0) t
abbrev edge (s : Fin n) (l q : Pair k) : Module.End ℂ (Flow M C) :=
  mark (T.event 1) s l q
abbrev scale (d : Bit) := factor k (T.height d)

theorem hp : 0 ≤ T.p := T.place.hp

theorem hp' : T.p ≤ 1 := T.place.hu

theorem hb (s : Fin n) : T.b.family s = query (T.D s).L T.p (T.place.V s) := rfl

theorem score_nonneg (F : Flow M C) : 0 ≤ T.score F := weight_nonneg _

theorem scale_nonneg (d : Bit) : 0 ≤ T.scale d := factor_pos _ _

theorem score_add (F G : Flow M C) : T.score (F+G) ≤ 2 * (T.score F + T.score G) :=
  weight_add_le _ _

theorem score_base (v : State C) : T.score (Flow.base M v) = weight v :=
  base_weight _ _ le_rfl _

theorem head_local (ht : t.val < m) : Local m (T.head (C := C) t) :=
  firstBell_local _ ht

theorem edge_local (hs : s.val < m) (l q : Pair k) : Local m (T.edge (C := C) s l q) :=
  mark_local _ hs _ _

theorem first_total (J : Finset (Fin n)) {a : ℝ} {F : Flow M C} (h : T.risk 0 F a) :
    ∑ t ∈ J, T.score (T.head t F) ≤
      2 * (T.scale 0 * T.score F + n * (Real.exp (-(k : ℝ)) * a)) :=
  first_score J h (T.height_ge _)

structure Source (F : Flow M C) : Prop where
  early : ∀ s, T.earlier s F
  mass : T.score F ≤ 1
  cost : ∀ d, T.risk d F 1

theorem source (C : Protocol k n) (c j : Bit) :
    T.Source (Flow.base M (T.place.input C c j)) where
  early s := Matched.ordinary _ _ (sector_mono (fun _ h i _ => h i (Nat.zero_le _))
    (trajectory_mem C T.b c j))
  mass := by rw [T.score_base,T.place.input_weight]
  cost d := (T.start _ _ d).mono (T.place.input_weight _ _ _).le

structure Change (s : Fin n) (F : Flow M C) (U : Pair k → Flow M C) where
  oracle : Pair k → Oracle k
  step : ∀ q, Matched T.D T.b s (oracle q) (U q) F
  zero : ∀ q, innerStep (T.b.family s) (oracle q) = 0
  row : Bound (T.p / k) (rowTable (T := Wire k) oracle)
  early : ∀ t, s < t → ∀ q, T.earlier t (U q)
  cost : ∀ q d, T.risk d (U q) 1

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
