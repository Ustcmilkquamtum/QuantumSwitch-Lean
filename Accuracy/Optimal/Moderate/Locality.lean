import Accuracy.Optimal.Moderate.MatchedRow

/-!
# Operators confined to a prefix

Such operators preserve the untouched suffix and every prescribed
replacement in that suffix. The closure rules also apply to complex
linear combinations of tests.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

variable {L N : Module.End ℂ (Flow M C)}

structure Local (m : ℕ) (L : Module.End ℂ (Flow M C)) : Prop where
  clear : ∀ {D : Fin n → Geometry k} {r : ℕ} {F : Flow M C},
    m ≤ r → F ∈ coherent M C D r → L F ∈ coherent M C D r
  keeps : ∀ {D : Fin n → Geometry k} {b : Base (Wire k) (Private k) n}
    {s : Fin n} {K : Oracle k} {F G : Flow M C},
    m ≤ s.val → Matched D b s K F G → Matched D b s K (L F) (L G)

namespace Local

theorem mono (h : Local m L) (hm : m ≤ r) : Local r L :=
  ⟨fun e => h.clear (hm.trans e),fun e => h.keeps (hm.trans e)⟩

theorem add (h : Local m L) (e : Local m N) : Local m (L+N) :=
  ⟨fun a hF => Submodule.add_mem _ (h.clear a hF) (e.clear a hF),
    fun a hF => (h.keeps a hF).add (e.keeps a hF)⟩

theorem sub (h : Local m L) (e : Local m N) : Local m (L-N) :=
  ⟨fun a hF => Submodule.sub_mem _ (h.clear a hF) (e.clear a hF),
    fun a hF => (h.keeps a hF).sub (e.keeps a hF)⟩

theorem smul (h : Local m L) (a : ℂ) : Local m (a • L) :=
  ⟨fun e hF => Submodule.smul_mem _ a (h.clear e hF),fun e hF => (h.keeps e hF).smul a⟩

theorem comp (h : Local m L) (e : Local m N) : Local m (L.comp N) :=
  ⟨fun a hF => h.clear a (e.clear a hF),fun a hF => h.keeps a (e.keeps a hF)⟩

theorem mul (h : Local m L) (e : Local m N) : Local m (L*N) := h.comp e

theorem identity : Local m (1 : Module.End ℂ (Flow M C)) := ⟨fun _ h => h,fun _ h => h⟩

theorem sum {T : Type} (J : Finset T) {U : T → Module.End ℂ (Flow M C)}
    (h : ∀ j ∈ J, Local m (U j)) : Local m (∑ j ∈ J, U j) := by
  constructor
  · intro D r F a hF
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j hj => (h j hj).clear a hF
  · intro D b s K F G a hF
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    exact Matched.sum J fun j hj => (h j hj).keeps a hF

end Local

abbrev FamilyOp (C : Protocol k n) :=
  ∀ A : Type, [Fintype A] → [DecidableEq A] → Module.End ℂ (Batch C A)

def uniform (M : Machine k n) (W : FamilyOp C) : Module.End ℂ (Flow M C) :=
  act (fun _ _ => W _)

structure OnPast (m : ℕ) (W : FamilyOp C) : Prop where
  vacant : ∀ {A : Type} [Fintype A] [DecidableEq A] {s : Fin n} {U : Batch C A},
    m ≤ s.val → Vacant s U → Vacant s (W A U)
  through : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s : Fin n} (N : Matrix (Fin k × B) (Fin k × A) ℂ) (U : Batch C A),
    m ≤ s.val → W B (stageX s N U) = stageX s N (W A U)
  read : ∀ {A : Type} [Fintype A] [DecidableEq A] {s : Fin n} (D : Geometry k)
    (f : Flag) (U : Batch C A), m ≤ s.val → W A (readSlot C s D f U) = readSlot C s D f (W A U)
  twins : ∀ {A : Type} [Fintype A] [DecidableEq A] {U V : Batch C A}
    {b : Base (Wire k) (Private k) n} {s : Fin n} {K : Oracle k},
    Twins b s K U V → Twins b s K (W A U) (W A V)

omit [NeZero k] in
theorem uniform_part (W : FamilyOp C) (E : Ensemble M C) (i : E.Index) (F : Flow M C) :
    E.part i ((uniform M W F) E) = W _ (E.part i (F E)) := rfl

theorem OnPast.locality {W : FamilyOp C} (h : OnPast m W) (M : Machine k n) :
    Local m (uniform M W) := by
  have clear : ∀ {D : Fin n → Geometry k} {r : ℕ} {F : Flow M C},
      m ≤ r → F ∈ coherent M C D r → uniform M W F ∈ coherent M C D r := by
    intro D r F e hF s hs
    let E := Ensemble.run M C D s.val
    have ha := hF s hs
    have hm := e.trans hs
    constructor
    · intro i
      have hp := ha.1 i
      rw [uniform_part]
      refine ⟨h.vacant hm hp.1,?_⟩
      rw [applyX_eq,← h.through _ _ hm]
      exact congrArg (W _) hp.2
    · apply Ensemble.point_ext
      rintro ⟨i,f,j⟩
      rw [uniform_part,ha.2,Ensemble.part_passage,Ensemble.part_passage,
        uniform_part,h.through _ _ hm,h.read _ _ _ hm]
  refine ⟨clear,?_⟩
  intro D b s K F G a hFG
  exact ⟨clear a hFG.left,clear a hFG.right,fun i => h.twins (hFG.pair i)⟩

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
