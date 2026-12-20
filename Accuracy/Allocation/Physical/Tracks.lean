import Accuracy.Allocation.Physical.Opening

/-! # All marked calls in one common index family -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {M N : ℕ} {C : Layout I T} {p : ℝ} {c : SwitchCircuit T M N}

abbrev Tracks (I : Type) (T : Register) := Cuts I T T.controlled T.controlled

structure Expansion (C : Layout I T) (p : ℝ) (c : SwitchCircuit T M N)
    (G : Tracks I T) : Prop where
  valid : G.Each fun P => P.Valid M
  run : ∀ Z s t B ρ, (G.total fun P => P.value Z s t B ρ) =
    selected c (active C p Z s t) B ρ

theorem expansion (C : Layout I T) (hp : 0 ≤ p) (hp' : p ≤ 1) (c : SwitchCircuit T M N) :
    ∃ G : Tracks I T, Expansion C p c G := by
  choose F hF using fun i : Fin N => Stops.build C hp hp' i c (Finset.mem_univ _)
  refine ⟨Ensemble.bundle F,?_,?_⟩
  · rw [Ensemble.each_bundle,← count_all M N]
    exact fun i => (hF i).valid
  · intro Z s t B ρ
    rw [Ensemble.total_bundle,selected,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hF i).run Z s t B ρ

abbrev archive (G : Tracks I T) : History where
  J := Register.of (Σ x : G.J, (G.get x).back.J)
  r j := (G.get j.1).front.m
  u j := ((G.get j.1).back.get j.2).m

def record (G : Tracks I T) (Z : CMatrix (Pair I)) : SlotsMap I T (archive G) :=
  fun j => (G.get j.1).operator Z 1 1 j.2

omit [Nonempty I] [DecidableEq I] [Fintype I] in
theorem archive_sum {A : Type} [AddCommMonoid A] (G : Tracks I T)
    (f : (archive G).J → A) :
    ∑ j, f j = ∑ x : G.J, ∑ y : (G.get x).back.J, f ⟨x,y⟩ :=
  Fintype.sum_sigma f

variable {G : Tracks I T}

omit [Nonempty I] in
theorem Expansion.scaled (h : Expansion C p c G) (Z : CMatrix (Pair I))
    (s t : ℝ) (x : G.J) (y : (G.get x).back.J) (w : (G.get x).records y) :
    scaleMap M s t (record G Z) ⟨x,y⟩ w = (G.get x).operator Z s t y w :=
  ((G.get x).operator_scale (h.valid x) Z s t y w).symm

omit [Nonempty I] in
theorem Expansion.count_le (h : Expansion C p c G) (j : (archive G).J) :
    (archive G).m j ≤ M := by
  obtain ⟨x,y⟩ := j
  have he := (h.valid x).length y
  simp only [Tape.len] at he
  change (G.get x).front.m + ((G.get x).back.get y).m ≤ M
  omega

omit [Nonempty I] in
theorem Expansion.operators (h : Expansion C p c G) (Z : CMatrix (Pair I)) (s t : ℝ)
    {U : Type} [Fintype U] (K : U → CMatrix T) :
    MatrixMap.ofKraus (slotKraus (scaleMap M s t (record G Z)) K) =
      selected c (active C p Z s t) (MatrixMap.ofKraus K) := by
  apply LinearMap.ext
  intro ρ
  rw [← h.run]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sigma,
    Fintype.sum_prod_type,slotKraus]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [h.scaled]
  exact (G.get x).operator_value Z s t K ρ

omit [Nonempty I] in
theorem Expansion.realizes (h : Expansion C p c G) (Z : CMatrix (Pair I)) (A : Channel T T)
    (hA : A.map = MatrixMap.ofKraus (kraus C p Z)) :
    Realizes c A (record G Z) := by
  intro U _ K ρ
  have eq : scaleMap M 1 1 (record G Z) = record G Z := by
    funext j w
    simp [scaleMap]
  rw [hA,← active_one,← h.operators,eq]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sigma,
    Fintype.sum_prod_type,slotKraus]

omit [Nonempty I] in
theorem Expansion.subrealizes (h : Expansion C p c G) (Z : CMatrix (Pair I))
    (w : ℝ) (A : Channel T T) (hA : A.map = MatrixMap.ofKraus (boosted C p w Z)) :
    Subrealizes c A (scaleMap M (shrink p w) (Real.sqrt w) (record G Z)) := by
  intro U _ K
  rw [h.operators,hA]
  exact selected_difference c _ _ _ (MatrixMap.ofKraus_completelyPositive _)
    (MatrixMap.ofKraus_completelyPositive _) (MatrixMap.ofKraus_completelyPositive _)
    (boosted_difference C p w Z)

end QuantumSwitch.Accuracy.Allocation.Physical
