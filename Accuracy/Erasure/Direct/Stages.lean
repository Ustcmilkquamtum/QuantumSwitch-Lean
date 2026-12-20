import Accuracy.Erasure.Direct.Stage

/-!
# Physical first-return histories

Refine the outcomes of every instrument before the handoff by Kraus
indices. The marking identity counts the selected suboperation at each
query, including for stopping rules depending on earlier outcomes.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

variable {T W X H Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

theorem stages (c : Provider (homPorts S T) T W X Ω) :
    ∃ J : Register, ∃ D : J → Stage T W X, Stages c J D := by
  induction c with
  | @handoff X Ω H L next =>
    refine ⟨Register.of (X × (W × H)),
      fun i => ⟨H, .pre (L.kraus i) .done, fun A => next.channel (fun _ => A)⟩, ?_⟩
    constructor
    · intro _
      exact Nat.zero_le _
    · intro A
      rw [use_handoff, L.map_eq_ofKraus, lifted_sum (Y := W.tensor H), extend_sum]
      apply LinearMap.ext
      intro ρ
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      rfl
    · intro A ρ
      have ht := L.tracePreserving ρ
      rw [L.map_eq_ofKraus, lifted_sum (Y := W.tensor H), LinearMap.sum_apply, Matrix.trace_sum] at ht
      exact ht
    · intro A B b hb hr ρ hρ
      have hp := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
      simp only [Prefix.mark, LinearMap.zero_comp, LinearMap.zero_apply, Matrix.trace_zero,
        Complex.zero_re, Finset.sum_const_zero]
      positivity
  | @query Ω s hs H next ih =>
    obtain ⟨J,D,hd⟩ := ih
    refine ⟨J, fun j => (D j).call, ?_⟩
    constructor
    · intro j
      rw [Finset.card_insert_of_notMem hs]
      exact Nat.succ_le_succ (hd.le j)
    · intro A
      simp only [use_call, hd.total, Stage.run_call]
      apply LinearMap.ext
      intro ρ
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    · intro A ρ
      exact (hd.trace A ((A.prod (Channel.idChannel H)).map ρ)).trans
        ((A.prod (Channel.idChannel H)).tracePreserving ρ)
    · intro A B b hb hr ρ hρ
      have hp := (A.prod (Channel.idChannel H)).mapsPositive ρ hρ
      have hm := hd.count A B b hb hr _ hp
      rw [(A.prod (Channel.idChannel H)).tracePreserving] at hm
      have hw := congrArg Complex.re (hd.trace A (extend H B ρ))
      rw [Complex.re_sum] at hw
      have heq (j : J) : ((D j).call.before.mark A.map B ρ).trace.re =
          ((D j).before.mark A.map B ((A.prod (Channel.idChannel H)).map ρ)).trace.re +
          ((D j).before.run A.map (extend H B ρ)).trace.re := by
        exact (congrArg (fun x => x.trace.re) (Prefix.mark_call (D j).before A.map B ρ)).trans
          (by rw [Matrix.trace_add, Complex.add_re])
      simp only [heq, Finset.sum_add_distrib, hw, Finset.card_insert_of_notMem hs,
        Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, add_mul]
      exact add_le_add hm (hr H ρ hρ)
  | @branch X Ω ι inst Z M next ih =>
    classical
    choose J D hd using ih
    choose L hL using fun i => MatrixMap.exists_kraus_of_choi_psd (M.op i) (M.cp i)
    refine ⟨Register.of (Σ i, (X × Z i) × (J i).basis),
      fun k => (D k.1 k.2.2).pre (L k.1 k.2.1), ?_⟩
    constructor
    · rintro ⟨i,b,j⟩
      exact (hd i).le j
    · intro A
      apply LinearMap.ext
      intro ρ
      simp only [use_branch, (hd _).total, hL, lifted_sum, extend_sum, Stage.run_pre,
        LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Register.of,
        Fintype.sum_sigma, Fintype.sum_prod_type]
    · intro A ρ
      rw [← M.total ρ]
      simp only [hL, lifted_sum, Register.of, Fintype.sum_sigma, Fintype.sum_prod_type,
        Stage.pre, Prefix.run, LinearMap.sum_apply, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun z _ => (hd i).trace A (Comb.lift (L i (x,z)) ρ)
    · intro A B b hb hr ρ hρ
      have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hd i).count A B b hb hr _
        (MatrixMap.isCompletelyPositive_mapsPositive _ (M.cp i) ρ hρ)
      rw [← Finset.mul_sum, ← Complex.re_sum, M.total] at hm
      refine le_trans (le_of_eq ?_) hm
      simp only [Register.of, Fintype.sum_sigma, Fintype.sum_prod_type, Stage.pre,
        hL, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Matrix.trace_sum,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (f := fun j x => ∑ z, ((D i j).before.mark A.map B
        (L i (x,z) * ρ * (L i (x,z))ᴴ)).trace.re)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ =>
        congrArg (fun x => x.trace.re) (Prefix.mark_pre (D i j).before (L i (x,z)) A.map B ρ)

end QuantumSwitch.Accuracy.Erasure.Direct
