import Accuracy.Optimal.Moderate.Emitted

/-! # A selected emission with any reference or captured-coordinate test -/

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

variable {d : Bit} {e : M.Event} {p : ℝ} {W : Basis k}

def Announces (e : M.Event) (s : Fin n) (d : Bit) : Prop :=
  ∀ z f j, e z s f j = true → f = (true,.inl d)

def watched (C : Protocol k n) (D : Fin n → Geometry k)
    (b : Base (Wire k) (Private k) n) (s : Fin n) (e : M.Event) (d : Bit) :
    Submodule ℂ (Flow M C) where
  carrier := {F | F ∈ coherent M C D (s.val+1) ∧ gate e s F = F ∧
    let E := Ensemble.run M C D (s.val+1)
    ∀ i, E.part i (F E) ∈ emitted C _ b s (D s) d}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,map_zero _,?_⟩
    intro E i
    rw [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  add_mem' {F G} h j := by
    refine ⟨Submodule.add_mem _ h.1 j.1,by rw [map_add,h.2.1,j.2.1],?_⟩
    intro E i
    rw [Pi.add_apply,map_add]
    exact Submodule.add_mem _ (h.2.2 i) (j.2.2 i)
  smul_mem' z F h := by
    refine ⟨Submodule.smul_mem _ _ h.1,by rw [map_smul,h.2.1],?_⟩
    intro E i
    rw [Pi.smul_apply,map_smul]
    exact Submodule.smul_mem _ _ (h.2.2 i)

theorem watch (h : Early D b s F) (he : Announces e s d) :
    gate e s F ∈ watched C D b s e d := by
  refine ⟨(gate_local e (m := s.val+1) (t := s) (Nat.lt_succ_self _)).clear le_rfl
    (later h.left (Nat.le_succ _)),gate_idem _ _ _,?_⟩
  dsimp only
  rw [Ensemble.run_succ M C D s.isLt]
  let E := Ensemble.run M C D s.val
  rintro ⟨i,f,j⟩
  rw [gate_part]
  split
  · rename_i hg
    have hn : s ∉ E.selected e i :=
      fun h => Nat.lt_irrefl _ (Ensemble.selected_lt M C D _ i e h)
    have hf : e (E.state i) s f j = true := by
      change s ∈ submit (e (E.state i) s f j) s (E.selected e i) at hg
      by_contra ha
      exact hn (by simpa only [submit,ite_eq_right ha] using hg)
    have hF : F (E.advance s (D s)) = E.passage s (D s) (F E) := (h.left s le_rfl).2
    have hp := he _ _ _ hf
    subst f
    rw [hF,Ensemble.part_passage]
    exact emitted_X (emitted_read (h.pair i).before (D s) d) _
  · exact Submodule.zero_mem _

theorem watch_first (h : F ∈ watched C D b s e d) (q : Pair k) :
    unit (stored s) q F ∈ watched C D b s e d := by
  refine ⟨(first_local (t := s) (Nat.lt_succ_self _) q).clear le_rfl h.1,by rw [← unit_gate,h.2.1],?_⟩
  exact fun i => emitted_first (h.2.2 i) q

theorem watch_ref (h : F ∈ watched C D b s e d) (q : Pair k) :
    unit ref q F ∈ watched C D b s e d := by
  refine ⟨(ref_local (m := s.val+1) q).clear le_rfl h.1,by rw [← unit_gate,h.2.1],?_⟩
  exact fun i => emitted_ref (h.2.2 i) q

theorem watch_trace (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (hF : F ∈ watched C D b s e d) (hG : G ∈ watched C D b s e d) (q : Pair k)
    (hm : s.val < m) (hn : m ≤ n) :
    let E := Ensemble.run M C D m
    overlap (F E) (unit (half s) q G E) = trUnit q * overlap (F E) (G E) := by
  dsimp only
  have h := (second_local (t := s) (m := s.val+1) (Nat.lt_succ_self _) q).clear le_rfl hG.1
  rw [suffix hF.1 h hm hn,suffix hF.1 hG.1 hm hn,Ensemble.split_pair,
    Ensemble.split_pair _ (F _) (G _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => emitted_trace hp hb (hF.2.2 i) (hG.2.2 i) q

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
