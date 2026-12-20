import Paper.Exact.Binary
import QuantumSwitch.Channels.Entry
import QuantumSwitch.QueryComplexity.Provider

/-! # Letter Corollary 1 and the exact clause of Supplemental Corollary S4.1 -/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT

variable {d q : ℕ}

theorem exact_of_zero {T : Register} [Nonempty T] {M N : ℕ} {c : SwitchCircuit T M N}
    (h : c.Simulates 0) : c.Exact :=
  fun A B => congrArg Channel.map (h A B).eq_of_zero

/-- No finite cost realizes the complete switch with error zero. -/
theorem Q_zero (hd : 2 ≤ d) : QuantumSwitch.Q (.dim d) 0 = ⊤ := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  apply minimumCost_top
  rintro ⟨_,M,N,_,c,h⟩
  exact no_exact_switch hd c (exact_of_zero h)

/-- Every law is allowed to depend on the channel being supplied, including
a point mass chosen separately for each channel. -/
theorem no_exact_dilation (hd : 2 ≤ d) (E : Register) (μ : LawFamily (.dim d) E)
    (c : DilationCircuit (.dim d) E q) : ¬ DilationCircuit.Simulates c μ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  intro h
  let φ := basisVector (T := .dim d) (⟨0, by omega⟩ : Fin d)
  exact no_exact_switch hd _ (exact_of_zero (h.toSwitch φ))

theorem costFor_zero (hd : 2 ≤ d) (E : Register) (μ : LawFamily (.dim d) E) :
    costFor (.dim d) E μ 0 = ⊤ := by
  apply minimumCost_top
  rintro ⟨_,c,h⟩
  exact no_exact_dilation hd E μ c h

end QuantumSwitch.Paper.Exact
