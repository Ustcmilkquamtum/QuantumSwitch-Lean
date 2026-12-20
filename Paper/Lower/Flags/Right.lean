import Paper.Lower.Flags.Noise

/-!
# Affine dependence of the switch on the second channel
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  {P A B : Channel T T} {a : ℝ}

private theorem affine_choi (L M N : MatrixMap T Z)
    (h : ∀ X, L X = (a : ℂ) • M X + ((1-a : ℝ) : ℂ) • N X) :
    MatrixMap.choi L =
      (a : ℂ) • MatrixMap.choi M + ((1-a : ℝ) : ℂ) • MatrixMap.choi N := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact congrFun (congrFun (h (Matrix.single i k 1)) j) l

private theorem mapped_mix (h : Mixture a P A B) (f : MatrixMap T Z) :
    MatrixMap.ofKraus (fun i => f (P.kraus i)) =
      (a : ℂ) • MatrixMap.ofKraus (fun i => f (A.kraus i)) +
      ((1-a : ℝ) : ℂ) • MatrixMap.ofKraus (fun i => f (B.kraus i)) := by
  apply MatrixMap.choi_inj
  rw [affine_choi (a := a)
    ((a : ℂ) • MatrixMap.ofKraus (fun i => f (A.kraus i)) +
      ((1-a : ℝ) : ℂ) • MatrixMap.ofKraus (fun i => f (B.kraus i))) (MatrixMap.ofKraus (fun i => f (A.kraus i)))
    (MatrixMap.ofKraus (fun i => f (B.kraus i))) (fun _ => rfl)]
  rw [choi_kraus_transform,choi_kraus_transform,choi_kraus_transform,← P.map_eq_ofKraus,
    ← A.map_eq_ofKraus,← B.map_eq_ofKraus,affine_choi P.map A.map B.map h]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem switch_right (h : Mixture a P A B) (C : Channel T T) :
    Mixture a (qSwitch C P) (qSwitch C A) (qSwitch C B) := by
  intro X
  have hr (G : Channel T T) :
      (qSwitch C G).map X = ∑ j,
        MatrixMap.ofKraus (fun i => switchOpRight (C.kraus j) (G.kraus i)) X := by
    rw [qSwitch_map_eq_ofKraus C G C.map_eq_ofKraus G.map_eq_ofKraus]
    change switchMap C.kraus G.kraus X = _
    rw [switchMap_apply]
    rfl
  rw [hr P,hr A,hr B,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (mapped_mix h (switchOpRight (C.kraus j))) X

end

end QuantumSwitch.Paper.Lower.Flags
