import QuantumSwitch.QueryComplexity.Dilation
import QIT.States.MaximallyMixed
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Which environment dimensions support a law for every channel?

The maximally mixed replacement has Choi rank d². Conversely the
canonical d²-dimensional environment embeds in every larger one.
Thus quantification over all law families has exactly the intended
nonempty instances.
-/

open QIT Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.LawFamily

variable {T E : Register}

theorem rank_bound {A : Channel T T} (μ : DilationLaw A E) :
    (MatrixMap.choi A.map).rank ≤ Fintype.card E := by
  obtain ⟨v⟩ := μ.nonempty
  have he := Dilation.frame_gram v.iso
  rw [v.realizes] at he
  rw [← he, Matrix.rank_self_mul_conjTranspose]
  exact Matrix.rank_le_card_width _

theorem mixed_choi (T : Register) [Nonempty T] :
    MatrixMap.choi (Channel.replacer (a := T) (State.maximallyMixed T)).map =
      (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix (T × T)) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [MatrixMap.choi, Channel.replacer_map, State.maximallyMixed_matrix,
    Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases e : i = j
  · subst j
    simp [Matrix.trace_single_eq_same]
  · simp [e,Matrix.trace_single_eq_of_ne _ _ (1 : ℂ) e]

theorem dimension [Nonempty T] (μ : LawFamily T E) :
    Fintype.card T ^ 2 ≤ Fintype.card E := by
  have h := rank_bound (T := T) (E := E) (μ (Channel.replacer (State.maximallyMixed T)))
  have hne : (Fintype.card T : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  rw [mixed_choi T, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hne), Matrix.rank_one, Fintype.card_prod, ← sq] at h
  exact h

def inclusion (f : T × T ↪ E) : ReferenceIsometry (T × T) E where
  matrix := Matrix.of fun j i => if f i = j then 1 else 0
  isometry := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem exists_iff [Nonempty T] :
    Nonempty (LawFamily T E) ↔ Fintype.card T ^ 2 ≤ Fintype.card E := by
  constructor
  · exact fun ⟨μ⟩ => dimension μ
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (T × T) ≤ Fintype.card E by simpa only [Fintype.card_prod, sq] using h)
    exact ⟨fun A => DilationLaw.fixed ((Dilation.canonical A).embed (inclusion f))⟩

end QuantumSwitch.LawFamily
