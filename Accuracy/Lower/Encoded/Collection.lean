import Accuracy.Lower.Encoded.AttemptTree

/-!
# A finite tree that collects a bank of successful programs

A stop on the first m successes gives an exact product resource on the
success branch, including when the continuation uses other queries.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {S : Type} [DecidableEq S] {k : ℕ} [NeZero k] {m : ℕ}
    {P : Probability} {X Y : Register} {Ω Δ : Finset S}

def roll {U : Type} (e : ℝ) (A B : CMatrix U) : CMatrix U :=
  ((1-e:ℝ):ℂ) • A + (e:ℂ) • B

theorem combine {U : Type} (P : Probability) (n m : ℕ) (A B : CMatrix U) :
    (P.p:ℂ) • roll (miss P n m) A B +
      ((1-P.p:ℝ):ℂ) • roll (miss P n (m+1)) A B =
        roll (miss P (n+1) (m+1)) A B := by
  unfold roll
  rw [miss]
  push_cast
  module

def Supplies (P : Probability) (l : Bit) (Ω : Finset S) (σ : State Y)
    (d : Driver k (withBank k m X) Y Δ) : Prop :=
  ∃ c : Driver k X Y (Ω ∪ Δ), ∀ (F : S → Box k) (A : Active k),
    (∀ s ∈ Ω, F s = oracle P l A) → ∀ ρ : CMatrix X,
    c.run (fill F) ρ =
      roll (miss P Ω.card m)
        (d.run (fill F) (ρ ⊗ₖ (Words.productState (Port.choiState A) m).matrix))
        (ρ.trace • σ.matrix)

theorem supplied_zero (l : Bit) (σ : State Y) (d : Driver k (withBank k 0 X) Y Δ)
    (hd : Disjoint Ω Δ) : Supplies P l Ω σ d := by
  obtain ⟨p,hp⟩ := pad X Ω (show Code k from ((neither,neither),0))
  let c := d.pre (X := X) (Program.append X (Words.productState (pair k) 0))
  refine ⟨p.seq c hd,?_⟩
  intro F A _ ρ
  rw [Circuit.run_seq,LinearMap.comp_apply,hp]
  unfold c
  rw [Circuit.run_pre,LinearMap.comp_apply,Program.append_map,empty_state _ (Port.choiState A)]
  simp [miss,roll]

theorem supplied_empty (l : Bit) (σ : State Y) (d : Driver k (withBank k (m+1) X) Y Δ) :
    Supplies P l ∅ σ d := by
  obtain ⟨p,hp⟩ := pad X (∅ ∪ Δ) (show Code k from ((neither,neither),0))
  refine ⟨p.post (Z := Y) (Channel.replacer σ),?_⟩
  intro F A _ ρ
  rw [Circuit.run_post,LinearMap.comp_apply,hp,Channel.replacer_map]
  simp [miss,roll]

theorem collect (h₀ : 0 < P.p) (h : P.p ≤ 1/4) (l : Bit)
    (x : X) (σ : State Y) (d : Driver k (withBank k m X) Y Δ)
    (hd : Disjoint Ω Δ) : Supplies P l Ω σ d := by
  induction Ω using Finset.induction_on generalizing X m with
  | empty =>
    cases m with
    | zero => exact supplied_zero l σ d hd
    | succ m => exact supplied_empty l σ d
  | @insert s Ω hs ih =>
    cases m with
    | zero => exact supplied_zero l σ d hd
    | succ m =>
      obtain ⟨ht,hu⟩ := Finset.disjoint_insert_left.mp hd
      let d' := d.pre (X := withBank k m (withPort k X)) (Channel.reindex (stackBank X k m))
      obtain ⟨yes,hy⟩ := ih (X := withPort k X) (m := m) (x,0,0) d' hu
      obtain ⟨no,hn⟩ := ih (X := X) (m := m+1) x d hu
      have hnew : s ∉ Ω ∪ Δ := by simp [hs,ht]
      obtain ⟨c,hc⟩ := try_once h₀ h l s hnew x yes no
      refine ⟨c.castSlots (Finset.insert_union _ _ _).symm,?_⟩
      intro F A ha ρ
      have ha' : ∀ t ∈ Ω, F t = oracle P l A := fun t ht => ha t (Finset.mem_insert_of_mem ht)
      rw [Circuit.run_castSlots,hc F A (ha s (Finset.mem_insert_self _ _)),hy F A ha',
        hn F A ha',Matrix.trace_kronecker,State.trace_eq_one,mul_one,Finset.card_insert_of_notMem hs]
      unfold d'
      rw [Circuit.run_pre,LinearMap.comp_apply,stackBank_state,combine]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
