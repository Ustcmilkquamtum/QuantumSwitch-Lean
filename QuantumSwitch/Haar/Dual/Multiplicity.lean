import QuantumSwitch.Haar.Dual.CharacterInner

/-!
# Dual Pieri multiplicities as exact Haar inner products

The original degree is n+1. Among the normalized negative characters,
only the parent diagram has overlap one. Among the ordinary characters
of degree n, each one-box removal has overlap one. All other overlaps
are zero.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open scoped Classical
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}
  {μ ν : YoungDiagram}

theorem pair_pieri (hn : n < Fintype.card T) (ν : YoungDiagram) {f : Func T}
    (hf : Continuous f) :
    pairing f (fun U => conj U.val.trace * char (n+1) ν U) =
      pairing f (charMinus (n+1) ν) +
        ∑ μ ∈ (shapes n).filter (fun μ => Branch μ ν), pairing f (char n μ) := by
  let J := (shapes n).filter (fun μ => Branch μ ν)
  have hs : Continuous (fun U : Frame T => ∑ μ ∈ J, char n μ U) :=
    continuous_finsetSum _ (fun μ _ => char_continuous n μ)
  simp_rw [pieri_character hn]
  rw [pairing_add hf (charMinus_continuous _ _) hs,
    pairing_sum hf (F := fun μ => char n μ) J (fun μ _ => char_continuous n μ)]

theorem positive_multiplicity (hn : n < Fintype.card T) (hμ : μ.card = n)
    (ν : YoungDiagram) :
    pairing (char (T := T) n μ) (fun U => conj U.val.trace * char (n+1) ν U) =
      if Branch μ ν then 1 else 0 := by
  have hd : μ.colLen 0 ≤ Fintype.card T := (colLen_le μ 0).trans (by omega)
  rw [pair_pieri hn ν (char_continuous _ _), ordinary_charMinus, zero_add]
  simp only [char_inner hμ hd, Finset.sum_ite_eq, mem_filter, mem_shapes, hμ, true_and]

theorem negative_multiplicity (hn : n+1 < Fintype.card T) (hμ : μ.card = n+1)
    (ν : YoungDiagram) :
    pairing (charMinus (T := T) (n+1) μ) (fun U => conj U.val.trace * char (n+1) ν U) =
      if μ = ν then 1 else 0 := by
  rw [pair_pieri (Nat.lt_of_succ_lt hn) ν (charMinus_continuous _ _),
    charMinus_inner hn hμ]
  simp only [charMinus_ordinary, sum_const_zero, add_zero]

theorem vacuum_multiplicity (hμ : μ.card = 0) (ν : YoungDiagram) :
    pairing (charMinus (T := T) 0 μ) (fun U => conj U.val.trace * char 0 ν U) =
      if μ = ν then 1 else 0 := by
  simp_rw [pieri_vacuum]
  exact charMinus_inner Fintype.card_pos hμ ν

end QuantumSwitch.Haar.Dual
