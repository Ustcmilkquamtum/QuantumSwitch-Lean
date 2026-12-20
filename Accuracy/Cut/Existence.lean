import Accuracy.Cut.Cost

/-!
# Every physical switch circuit admits the cut

A disjoint sum over measured outcomes and Kraus indices does not measure
the input of the stopped query or any of its surviving memory.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}
  (a : S → Bool) (c : Circuit (homPorts S T) X Y Ω)

structure Legal (d : Stop T X Y) : Prop where
  le : d.before.len ≤ num a Ω
  prescribed : Prescribed a c → d.before.len = num a Ω
  consecutive : Consecutive a c → 0 < d.before.len → d.before.len = num a Ω
  full : d.before.len = num a Ω → ∀ A A' B, (d.after A B).map = (d.after A' B).map
  unique : num (other a) Ω = 1 → ∀ A B B', (d.after A B).map = (d.after A B').map

structure Cuts (J : Register) (D : J → Stop T X Y) : Prop where
  legal : ∀ j, Legal a c (D j)
  total : ∀ A B, c.run (fill a A B) = ∑ j, (D j).run A B
  selected : ∀ A B, starts a c A B =
    ∑ j, if 0 < (D j).before.len then (D j).run A B else 0
  counted : Counted D (num a Ω)

private def halt {R : Register} (tail : Circuit (homPorts S T) (T.tensor R) Y Ω) :
    Stop T (T.tensor R) Y where
  R := R
  before := .done
  after A B := tail.channel fun s => if a s then A else B

private theorem halt_after {R : Register} (tail : Circuit (homPorts S T) (T.tensor R) Y Ω)
    (A B : Channel T T) :
    ((halt a tail).after A B).map = tail.run (fill a A B) := by
  apply run_congr
  intro s _
  cases hs : a s <;> simp [fill, hs]

private theorem at_second {s : S} {R : Register} (h : s ∉ Ω)
    (tail : Circuit (homPorts S T) (T.tensor R) Y Ω) (hs : a s = false) :
    Cuts a (.query s h R tail) (Register.of Unit) (fun _ => halt a tail) := by
  constructor
  · intro _
    constructor
    · exact Nat.zero_le _
    · intro hp
      symm
      simpa [Prescribed,hs,num_insert a h,halt,Prefix.len] using hp
    · simp [halt, Prefix.len]
    · intro hA A A' B
      have h0 : num a Ω = 0 := by simpa [num_insert a h, hs, halt, Prefix.len] using hA.symm
      rw [halt_after, halt_after]
      exact run_congr _ fun i hi => by simp [fill,num_zero a h0 hi]
    · intro hB A B B'
      have h0 : num (other a) Ω = 0 := by
        simpa [num_insert _ h, other, hs] using hB
      rw [halt_after, halt_after]
      apply run_congr
      intro i hi
      have he := num_zero _ h0 hi
      simp [other] at he
      simp [fill, he]
  · intro A B
    simp only [Register.of, Fintype.sum_unique, Circuit.run]
    have hf : fill a A B s = B.map := by simp [fill, hs]
    rw [hf, ← halt_after a tail]
    rfl
  · intro A B
    simp [starts, hs, halt, Prefix.len]
  · intro A E b hb _ ρ hρ
    have ht := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
    rw [Fintype.sum_unique]
    change (0 : CMatrix (T × R)).trace.re ≤ _
    rw [Matrix.trace_zero, Complex.zero_re]
    positivity

private theorem at_first {s : S} {R : Register} {J : Register} (h : s ∉ Ω)
    (tail : Circuit (homPorts S T) (T.tensor R) Y Ω) (hs : a s = true)
    {D : J → Stop T (T.tensor R) Y} (hd : Cuts a tail J D) :
    Cuts a (.query s h R tail) J (fun j => (D j).call) := by
  constructor
  · intro j
    have hc := hd.legal j
    have he : num a (insert s Ω) = num a Ω + 1 := by simp [num_insert a h, hs]
    constructor
    · rw [he]
      exact Nat.succ_le_succ hc.le
    · intro hp
      rw [he]
      exact congrArg Nat.succ (hc.prescribed (by simpa [Prescribed,hs] using hp))
    · intro hp _
      rw [he]
      exact congrArg Nat.succ (hc.prescribed (by simpa [Consecutive,hs] using hp))
    · intro hn
      rw [he] at hn
      exact hc.full (Nat.succ.inj hn)
    · intro hn
      exact hc.unique (by simpa [num_insert _ h, other, hs] using hn)
  · intro A B
    have hf : fill a A B s = A.map := by simp [fill, hs]
    simp only [run, hf, hd.total, Stop.run_call]
    ext ρ : 1
    simp [LinearMap.sum_apply]
  · intro A B
    have hf : fill a A B s = A.map := by simp [fill, hs]
    simp only [starts, hs, ite_true, run, hf, hd.total]
    ext ρ : 1
    simp [LinearMap.sum_apply, Stop.call, Prefix.len]
    rfl
  · rw [num_insert a h, ite_eq_left hs]
    exact hd.counted.call hd.total

/-- Cut the circuit before its first occurrence of a second-label query.
Different outcomes can have different input dimensions and different
numbers of queries left at the cut. -/
theorem exists_cuts (h : 0 < num (other a) Ω) :
    ∃ J : Register, ∃ D : J → Stop T X Y, Cuts a c J D := by
  induction c with
  | finish => simp at h
  | @query Y Ω s hs R tail ih =>
    cases he : a s with
    | false => exact ⟨_,_,at_second a hs tail he⟩
    | true =>
      have hn : 0 < num (other a) Ω := by
        simpa [num_insert _ hs, other, he] using h
      obtain ⟨J,D,hd⟩ := ih hn
      exact ⟨_,_,at_first a hs tail he hd⟩
  | @branch X Y Ω ι inst Z M tail ih =>
    classical
    choose J D hd using fun i => ih i h
    choose L hL using fun i => MatrixMap.exists_kraus_of_choi_psd (M.op i) (M.cp i)
    refine ⟨Register.of (Σ i, (X × Z i) × (J i).basis),
      fun k => (D k.1 k.2.2).pre (L k.1 k.2.1), ?_⟩
    constructor
    · rintro ⟨i,b,j⟩
      have hc := (hd i).legal j
      exact ⟨hc.le, fun hp => hc.prescribed (by rw [Prescribed] at hp; exact hp i),
        fun hp => hc.consecutive (by rw [Consecutive] at hp; exact hp i), hc.full, hc.unique⟩
    · intro A B
      apply LinearMap.ext
      intro ρ
      simp only [run, (hd _).total, hL, LinearMap.sum_apply, LinearMap.comp_apply,
        MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        Register.of, Fintype.sum_sigma, Fintype.sum_prod_type, Stop.run_pre, Comb.lift_apply]

    · intro A B
      apply LinearMap.ext
      intro ρ
      simp only [starts, (hd _).selected, hL, LinearMap.sum_apply, LinearMap.comp_apply,
        MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        Register.of, Fintype.sum_sigma, Fintype.sum_prod_type, Stop.run_pre]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun j _ => ?_
      by_cases hp : 0 < (D i j).before.len
      · have hn : 0 < ((D i j).pre (L i (x,z))).before.len := hp
        simp [hp, hn]
      · have hn : ¬0 < ((D i j).pre (L i (x,z))).before.len := hp
        simp [hp, hn]
    · exact Counted.branch M L hL (fun i => (hd i).counted)

end QuantumSwitch.Accuracy.Cut
