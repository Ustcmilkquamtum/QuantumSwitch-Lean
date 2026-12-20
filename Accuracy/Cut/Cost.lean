import Accuracy.Cut.Order

/-!
# Counting rare outcomes before a stopping time

Marking one use of A by a suboperation E sums the unnormalized
probabilities of all occurrences of its outcome, with multiplicity.
This counts each use on each actual history, including variable-length
histories.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Circuit
open scoped ComplexOrder MatrixOrder

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

def Prefix.mark {X Y : Register} (p : Prefix T X Y) (A E : MatrixMap T T) : MatrixMap X Y :=
  match p with
  | .done => 0
  | .pre U d => (d.mark A E).comp (Comb.lift U)
  | @Prefix.call _ R _ d =>
    (d.mark A E).comp (MatrixMap.kron A (Channel.idChannel R).map) +
    (d.run A).comp (MatrixMap.kron E (Channel.idChannel R).map)

theorem Prefix.mark_call {R : Register} (p : Prefix T (T.tensor R) Y)
    (A E : MatrixMap T T) (ρ : CMatrix (T × R)) :
    p.call.mark A E ρ = p.mark A E (MatrixMap.kron A (Channel.idChannel R).map ρ) +
      p.run A (MatrixMap.kron E (Channel.idChannel R).map ρ) := rfl

theorem Prefix.mark_pre {Z : Register} (p : Prefix T Z Y)
    (U : Matrix Z X ℂ) (A E : MatrixMap T T) (ρ : CMatrix X) :
    (Prefix.pre U p).mark A E ρ = p.mark A E (U * ρ * Uᴴ) := by
  change p.mark A E (Comb.lift U ρ) = _
  rw [Comb.lift_apply]

def Rare (E : MatrixMap T T) (b : ℝ) : Prop :=
  ∀ R : Register, ∀ ρ : CMatrix (T × R), ρ.PosSemidef →
    (MatrixMap.kron E (Channel.idChannel R).map ρ).trace.re ≤ b * ρ.trace.re

def Counted {J : Register} (D : J → Stop T X Y) (n : ℕ) : Prop :=
  ∀ (A : Channel T T) (E : MatrixMap T T) (b : ℝ), 0 ≤ b → Rare (T := T) E b →
  ∀ ρ : CMatrix X, ρ.PosSemidef →
    ∑ j, ((D j).before.mark A.map E ρ).trace.re ≤ (n : ℝ) * b * ρ.trace.re

theorem prefixes_trace {J : Register} {a : S → Bool} {c : Circuit (homPorts S T) X Y Ω}
    {D : J → Stop T X Y} (h : ∀ A B, c.run (fill a A B) = ∑ j, (D j).run A B)
    (A : Channel T T) (ρ : CMatrix X) :
    ∑ j, ((D j).before.run A.map ρ).trace = ρ.trace := by
  have he := c.run_tp _ (fill_tp a A A) ρ
  rw [h, LinearMap.sum_apply, Matrix.trace_sum] at he
  simpa only [Stop.run_trace] using he

theorem Counted.call {J R : Register} {a : S → Bool}
    {c : Circuit (homPorts S T) (T.tensor R) Y Ω}
    {D : J → Stop T (T.tensor R) Y}
    (h : Counted D (num a Ω)) (h' : ∀ A B, c.run (fill a A B) = ∑ j, (D j).run A B) :
    Counted (J := J) (fun j => (D j).call) (num a Ω + 1) := by
  intro A E b hb he ρ hρ
  have hp := (A.prod (Channel.idChannel R)).mapsPositive ρ hρ
  have hm := h A E b hb he _ hp
  rw [(A.prod (Channel.idChannel R)).tracePreserving] at hm
  have hw := congrArg Complex.re (prefixes_trace h' A
    (MatrixMap.kron E (Channel.idChannel R).map ρ))
  rw [Complex.re_sum] at hw
  have heq (j : J) : ((D j).call.before.mark A.map E ρ).trace.re =
      ((D j).before.mark A.map E ((A.prod (Channel.idChannel R)).map ρ)).trace.re +
      ((D j).before.run A.map (MatrixMap.kron E (Channel.idChannel R).map ρ)).trace.re := by
    exact (congrArg (fun x => x.trace.re) (Prefix.mark_call (D j).before A.map E ρ)).trans
      (by rw [Matrix.trace_add, Complex.add_re])
  simp only [heq,
    Finset.sum_add_distrib, hw, Nat.cast_add, Nat.cast_one]
  rw [add_mul, one_mul, add_mul]
  exact add_le_add hm (he R ρ hρ)

theorem Counted.branch {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Register}
    {J : ι → Register} {D : ∀ i, J i → Stop T (Z i) Y}
    (M : Instrument X Z) (L : ∀ i, X × Z i → Matrix (Z i) X ℂ)
    (hL : ∀ i, M.op i = MatrixMap.ofKraus (L i))
    {n : ℕ} (h : ∀ i, Counted (D i) n) :
    Counted (J := Register.of (Σ i, (X × Z i) × (J i).basis))
      (fun k => (D k.1 k.2.2).pre (L k.1 k.2.1)) n := by
  intro A E b hb he ρ hρ
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i A E b hb he _
    (MatrixMap.isCompletelyPositive_mapsPositive _ (M.cp i) ρ hρ)
  rw [← Finset.mul_sum, ← Complex.re_sum, M.total] at hm
  refine le_trans (le_of_eq ?_) hm
  simp only [Register.of, Fintype.sum_sigma, Fintype.sum_prod_type, Stop.pre,
    hL, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun j x => ∑ z, ((D i j).before.mark A.map E
    (L i (x,z) * ρ * (L i (x,z))ᴴ)).trace.re)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ =>
    congrArg (fun x => x.trace.re) (Prefix.mark_pre (D i j).before (L i (x,z)) A.map E ρ)

end QuantumSwitch.Accuracy.Cut
