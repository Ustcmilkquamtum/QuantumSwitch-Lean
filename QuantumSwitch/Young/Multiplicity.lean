import QuantumSwitch.Young.Paths
import QuantumSwitch.Young.Bell.Trace
import QuantumSwitch.Young.Trace

/-! # Multiplicity of one path on the tensor representation -/

open Matrix QIT Equiv QuantumSwitch.Young.Bell
open scoped Classical ComplexOrder
noncomputable section
namespace QuantumSwitch.Young

variable {n d i j : ℕ} {μ ν : YoungDiagram}

theorem bot_of_zero (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext ((Finset.card_eq_zero.mp h).trans YoungDiagram.cells_bot.symm)

theorem schur_bot (T : Type) [Fintype T] [DecidableEq T] : schur T 0 ⊥ = 1 := by
  have hs : shapes 0 = {⊥} := by
    ext μ
    rw [mem_shapes, Finset.mem_singleton]
    exact ⟨bot_of_zero, by rintro rfl; rfl⟩
  simpa [hs] using schur_sum T 0

theorem extend_cut {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Perm (Fin (n+1)) →* Matrix E E ℂ} (h : UnitaryRep ρ)
    (p : (Fin n → ℤ) → Prop) (ν : YoungDiagram) :
    cut h (fun z => shapeOf z = ν ∧ p (trim z)) =
      sector h ν * cut h.subgroup p := by
  apply ext_joint h
  intro x v hv e
  rw [cut_apply _ _ e, ← mulVec_mulVec, cut_apply _ _ e.trim]
  change (if diagram x = ν ∧ p (word (trim x)) then v else 0) = _
  split_ifs <;> simp_all [sector_apply _ _ e]

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

theorem compressed_step (hn : μ.card = n) (hd : μ.colLen 0 ≤ Fintype.card T)
    (h : Adds μ ν (i,j)) {A : CMatrix (Words n T)} (ha : schur T n μ * A = A) :
    (contraction T n).block ν * A =
      (upward (Fintype.card T) μ i : ℂ) • A := by
  have he := (contraction T n).transition hn hd h.up
  rw [grow_eq h.up,h.grow] at he
  change (contraction T n).block ν * schur T n μ =
    upward (Fintype.card T) μ i • schur T n μ at he
  have hf := congrArg (fun B => B * A) he
  simp only [Matrix.mul_assoc,Matrix.smul_mul,ha] at hf
  refine hf.trans ?_
  ext
  simp [Complex.real_smul]

theorem path_multiplicity (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (hn : μ.card = n) (hd : μ.colLen 0 ≤ Fintype.card T) :
    ∃ p : (Fin n → ℤ) → Prop, schur T n μ * cut (wires_unitary T n) p =
        cut (wires_unitary T n) p ∧
      (cut (wires_unitary T n) p).trace = (weylR (Fintype.card T) μ : ℂ) := by
  induction n generalizing μ with
  | zero =>
    rw [bot_of_zero hn,weylR_bot]
    refine ⟨fun _ => True, ?_, ?_⟩
    · rw [schur_bot,Matrix.one_mul]
    have he : cut (wires_unitary T 0) (fun _ => True) = 1 := by
      apply ext_joint (wires_unitary T 0)
      intro x v hv e
      rw [cut_apply _ _ e,ite_true,one_mulVec]
    rw [he]
    simp [trace_one,Words]
  | succ n ih =>
    obtain ⟨i,hi⟩ := exists_down (by omega : 0 < μ.card)
    have h := add_shrink hi
    have hd' : (shrink μ i).colLen 0 ≤ Fintype.card T :=
      (le_max_left _ _).trans (h.height.symm.le.trans hd)
    have hn' := Nat.succ.inj (h.size.symm.trans hn)
    obtain ⟨p,hp,ht⟩ := ih hn' hd'
    refine ⟨fun z => shapeOf z = μ ∧ p (trim z), ?_, ?_⟩
    · rw [extend_cut, schur, ← Matrix.mul_assoc,sector_square]
    rw [extend_cut,← show schur T (n+1) μ = sector (wires_unitary T (n+1)) μ from rfl,
      ← block_trace (T := T),compressed_step hn' hd' h hp,
      trace_smul, smul_eq_mul, ht, h.weylR_up hd', Complex.ofReal_mul, mul_comm]

def weyl (d : ℕ) (μ : YoungDiagram) : ℕ := ⌊weylR d μ⌋₊

theorem weyl_cast (d : ℕ) (μ : YoungDiagram) :
    (weyl d μ : ℝ) = weylR d μ := by
  by_cases hd : μ.colLen 0 ≤ d
  · by_cases hp : d = 0
    · have hm : μ = ⊥ := by
        apply YoungDiagram.ext
        rw [YoungDiagram.cells_bot,Finset.eq_empty_iff_forall_notMem]
        rintro ⟨i,j⟩ h
        have := row_pos.mp (lt_of_le_of_lt (Nat.zero_le _)
          (YoungDiagram.mem_iff_lt_rowLen.mp h))
        omega
      simp [weyl,hm,weylR_bot]
    let : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    obtain ⟨p,_,ht⟩ := path_multiplicity (Fin d) (μ := μ) rfl (by simpa)
    rw [trace_projection (cut_square _ _),Fintype.card_fin] at ht
    have he := congrArg Complex.re ht
    simp only [Complex.natCast_re,Complex.ofReal_re] at he
    rw [weyl, ← he,Nat.floor_natCast]
  simp [weyl,weylR,hd]

theorem weyl_pos (hd : μ.colLen 0 ≤ d) : 0 < weyl d μ := by
  have := weylR_pos hd
  rw [← weyl_cast] at this
  exact Nat.cast_pos.mp this

end QuantumSwitch.Young
