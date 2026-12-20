import Accuracy.Cut.Untouched
import Accuracy.Cut.Routes

/-! # The control-transfer bound at an arbitrary first-second-label cut -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T X Y I J : Type} {Z W C : J → Type}
  [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
  [Fintype J] [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)]
  [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]

omit [DecidableEq T] [DecidableEq I] [Fintype I] in
theorem hidden_general_sheet {B R : Type} [Fintype R]
    (G : B → Matrix (T × R) I ℂ) :
    hidden_general G = hidden (sheet G) := by
  ext ⟨i,z⟩ ⟨i',z'⟩
  simp [hidden_general,hidden,sheet,Matrix.mul_apply,mul_comm]

omit [∀ j, DecidableEq (Z j)] in
theorem assembled [∀ j, Fintype (W j)] (K : ∀ j, W j → Matrix Y (C j) ℂ)
    (G : ∀ j, Z j → Matrix (C j) X ℂ) :
    MatrixMap.ofKraus (assemble K G) =
      ∑ j, (MatrixMap.ofKraus (K j)).comp (MatrixMap.ofKraus (G j)) := by
  simp only [MatrixMap.ofKraus_comp_ofKraus]
  exact (Circuit.sum_kraus_sigma (K := fun j => Z j × W j)
    (fun j k => K j k.2 * G j k.1)).symm

theorem return_transfer {E : Axes X T} {D : Axes Y T} {A B : Channel X Y} {ε : ℝ}
    (hc : CompleteBound A B ε) (h : Aligned E D B) (he : 0 ≤ ε)
    (P : Matrix T I ℂ) (hp : mass P = 1) (L : ∀ j, Channel (C j) Y)
    (G : ∀ j, Z j → Matrix (C j) X ℂ)
    (hf : A.map = ∑ j, (L j).map.comp (MatrixMap.ofKraus (G j))) :
    ∑ j, traceNorm (hidden_general (fun z => G j z * (E.F * P)) -
      hidden_general (fun z => G j z * (E.G * P))) ≤ 8 * Real.sqrt ε + 2 * ε := by
  choose K hk using fun j =>
    MatrixMap.exists_kraus_of_choi_psd (L j).map (L j).completelyPositive
  have ht (j : J) : ∑ k, (K j k)ᴴ * K j k = 1 := by
    have ht : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (K j)) := by
      rw [← hk]; exact (L j).tracePreserving
    simpa [MatrixMap.krausAdjoint] using MatrixMap.krausAdjoint_one_of_tracePreserving _ ht
  have ha : A.map = MatrixMap.ofKraus (assemble K G) := by
    rw [hf,assembled]
    simp only [hk]
  have hh := read_transfer hc h he P hp _ ha
  dsimp only at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ := untouched K G ht (E.F*P) D j
  have h₂ := untouched K G ht (E.G*P) D j
  dsimp only at h₁ h₂
  rw [← h₁, ← h₂]
  congr 2
  exact add_comm _ _

namespace Routes

variable {T X Y J : Register} {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S}
  {c : Circuit (Circuit.homPorts S T) X Y Ω} {D : J → Route T X Y}

theorem transfer {E : Axes X T} {H : Axes Y T} {A B : Channel T T}
    {M : Channel X Y} {ε : ℝ}
    (d : Routes a c J D) (F : Trial T I) (hf : A.map = F.run)
    (hc : CompleteBound (c.channel (fun s => if a s then A else B)) M ε)
    (h : Aligned E H M) (he : 0 ≤ ε) (P : Matrix T I ℂ) (hp : mass P = 1) :
    ∑ j, traceNorm (hidden ((D j).before F (E.F * P)) -
      hidden ((D j).before F (E.G * P))) ≤ 8 * Real.sqrt ε + 2 * ε := by
  have hmap : (c.channel (fun s => if a s then A else B)).map =
      ∑ j, ((D j).stop.suffix A B).map.comp (MatrixMap.ofKraus ((D j).path.eval F)) := by
    refine Eq.trans ?_ (d.total F A B hf)
    apply Circuit.run_congr
    intro s _
    cases ha : a s <;> simp [fill,ha]
  have hh := return_transfer hc h he P hp (fun j => (D j).stop.suffix A B)
    (fun j => (D j).path.eval F) hmap
  simpa only [Route.before,hidden_general_sheet] using hh

end Routes

end QuantumSwitch.Accuracy.Cut
