import Accuracy.Allocation.Physical.Stop

/-! # Cutting an adaptive circuit at one designated second-label slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T X Y R : Register} {M N : ℕ} {Ω : Finset (Slots M N)}
    {C : Layout I T} {p : ℝ}

abbrev Cuts (I : Type) (T X Y : Register) := Ensemble (Stop I T X Y)

structure Stops (C : Layout I T) (p : ℝ) (i : Fin N)
    (d : Block T X Y Ω) (F : Cuts I T X Y) : Prop where
  valid : F.Each fun P => P.Valid (count Ω)
  run : ∀ Z s t B ρ, (F.total fun P => P.value Z s t B ρ) =
    d.run (onlyB (T := T) i (active C p Z s t) B) ρ

namespace Stops

variable {i : Fin N} {d : Block T (T.tensor R) Y Ω}
    {F : Cuts I T (T.tensor R) Y}

omit [Nonempty I] in
theorem call (h : Stops C p i d F) (a : Fin M) (ha : .inl a ∉ Ω) :
    Stops C p i (.query (.inl a) ha R d)
      (Ensemble.both (F.map fun P => P.pre (idle C p ⊗ₖ (1 : CMatrix R)) 1)
        (F.map fun P => P.burst C p)) := by
  constructor
  · rw [count_call ha,Ensemble.each_both,Ensemble.each_map,Ensemble.each_map]
    exact ⟨fun j => (h.valid j).pre _ 1, fun j => (h.valid j).burst C p⟩
  intro Z s t B ρ
  rw [Ensemble.total_both,Ensemble.total_map,Ensemble.total_map,Circuit.run,
    LinearMap.comp_apply]
  simp only [Stop.value_pre,Stop.value_burst,pow_one]
  change _ = d.run _ (MatrixMap.kron (active C p Z s t) (Channel.idChannel R).map ρ)
  have hx (f : Letter I → Stop I T (T.tensor R) Y → CMatrix Y) :
      (F.total fun P => ∑ a, f a P) = ∑ a, F.total (f a) := Finset.sum_comm
  rw [hx]
  simp only [h.run,active,active_run,map_add,map_sum]

theorem build (C : Layout I T) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin N)
    (d : Block T X Y Ω) (hi : .inr i ∈ Ω) :
    ∃ F : Cuts I T X Y, Stops C p i d F := by
  classical
  induction d with
  | finish _ => simp at hi
  | @query Y Ω j hj R next ih =>
    rcases j with j|j
    · obtain ⟨G,hG⟩ := ih ((Finset.mem_insert.mp hi).resolve_left (by simp))
      exact ⟨_,hG.call j hj⟩
    · by_cases hij : j = i
      · subst j
        obtain ⟨G,hG⟩ := Suffix.build C hp hp' next
        refine ⟨Ensemble.single (Stop.pure G),?_,?_⟩
        · rw [Ensemble.each_single,count_skip]
          refine ⟨hG.sound hp hp',fun k => ?_⟩
          change 0 + (G.get k).len = _
          rw [zero_add]
          exact hG.length k
        · intro Z s t B ρ
          rw [Ensemble.total_single,Stop.value_pure,hG.run,Circuit.run,
            LinearMap.comp_apply,passive_eq i hj]
          have he : onlyB (T := T) (M := M) i (active C p Z s t) B (.inr i) = B := by
            simp [onlyB]
          rw [he]
      · obtain ⟨G,hG⟩ := ih ((Finset.mem_insert.mp hi).resolve_left (by simp [Ne.symm hij]))
        refine ⟨G,?_,?_⟩
        · rw [count_skip]
          exact hG.valid
        · intro Z s t B ρ
          rw [hG.run,Circuit.run,LinearMap.comp_apply]
          have he : onlyB (T := T) (M := M) i (active C p Z s t) B (.inr j) =
              (Channel.idChannel T).map := by simp [onlyB,hij]
          rw [he,passive_run (T := T)]
  | @branch X Y Ω ι inst U D next ih =>
    choose G hG using fun j => ih j hi
    choose K hK using fun j => MatrixMap.exists_kraus_of_choi_psd (D.op j) (D.cp j)
    let H := Ensemble.bundle (fun j => Ensemble.bundle
      (fun k : X × U j => (G j).map fun P => P.pre (K j k) 0))
    refine ⟨H,?_,?_⟩
    · simp only [H,Ensemble.each_bundle,Ensemble.each_map]
      exact fun j k l => ((hG j).valid l).pre (K j k) 0
    · intro Z s t B ρ
      unfold H
      rw [Ensemble.total_bundle,Circuit.run,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Ensemble.total_bundle,LinearMap.comp_apply,hK]
      change _ = (next j).run _ (∑ k, K j k * ρ * (K j k)ᴴ)
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Ensemble.total_map,Stop.value_pre,pow_zero,one_smul,(hG j).run]

end Stops

end QuantumSwitch.Accuracy.Allocation.Physical
