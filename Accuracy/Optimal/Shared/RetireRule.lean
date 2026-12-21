import Accuracy.Optimal.Shared.FiniteNegative
import Accuracy.Optimal.Shared.RemoveRow
import Accuracy.Optimal.Shared.RetireNorm

/-!
# The one-row retiring instrument

The Kraus maps include the positive square roots of the quadrature weights.
First sum over directions at one fixed subset and then over subsets. The
normalizer acts on the input and never depends on the test direction.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

theorem form_mono {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {A B : CMatrix E} (hab : A ≤ B) (K : Matrix E F ℂ) :
    Kᴴ * A * K ≤ Kᴴ * B * K := by
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp hab).conjTranspose_mul_mul_same K

section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem removeRow_damp (s : Finset (Fin n)) (v : T → ℂ) {D : CMatrix T} (hd : 0 ≤ D) :
    let H := masked sᶜ (CFC.sqrt D)
    Hᴴ * masked s (ray v) * H =
       (removeRow s v)ᴴ * wordPower (n-s.card) D * removeRow s v := by
  intro H
  unfold H
  rw [masked_adjoint,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    ← (masked_disjoint disjoint_compl_right (ray v) (CFC.sqrt D)).eq,Matrix.mul_assoc,
    masked_mul,CFC.sqrt_mul_sqrt_self _ hd,removeRow_pullback]

theorem symTotal_damp (s : Finset (Fin n)) {D : CMatrix T} (hd : 0 ≤ D) :
    let H := masked sᶜ (CFC.sqrt D)
    Hᴴ * (masked s D * subsetSym (wires T n) s) * H =
       wordPower n D * subsetSym (wires T n) s := by
  intro H
  unfold H
  rw [masked_adjoint,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,← Matrix.mul_assoc,
    ← (masked_disjoint disjoint_compl_right D (CFC.sqrt D)).eq,
    Matrix.mul_assoc _ (subsetSym _ _), (masked_sym_compl s _).eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc (masked s D),masked_mul,
    CFC.sqrt_mul_sqrt_self _ hd,masked_complement]

end

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n R : ℕ}

namespace SphereRule

variable (F : SphereRule T n (3*R)) (s : Finset (Fin n))

def rowAmplitude (j : Fin F.size) : ℝ :=
  Real.sqrt (symDimension (Fintype.card T) R * F.weight j)

def rowMap (s : Finset (Fin n)) (j : Fin F.size) :
    Matrix (Words (n-s.card) T) (Words n T) ℂ :=
  F.rowAmplitude j • removeRow s (F.sample j)

def kraus (s : Finset (Fin n)) (j : Fin F.size) :
    Matrix (Words (n-s.card) T) (Words n T) ℂ :=
  F.rowMap s j * retireRoot T n R

theorem rowMap_pull (j : Fin F.size) (A : CMatrix (Words (n-s.card) T)) :
    (F.rowMap s j)ᴴ * A * F.rowMap s j =
      symDimension (Fintype.card T) R •
        (F.weight j • ((removeRow s (F.sample j))ᴴ * A * removeRow s (F.sample j))) := by
  rw [rowMap,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,rowAmplitude,Real.sq_sqrt,smul_smul]
  exact mul_nonneg (symDimension_pos Fintype.card_pos _).le (F.weight_nonneg _)

theorem rowMap_complete (hs : s.card = R) :
    ∑ j, (F.rowMap s j)ᴴ * F.rowMap s j = subsetSym (wires T n) s := by
  have hh (j : Fin F.size) := F.rowMap_pull s j 1
  simp only [Matrix.mul_one,removeRow_effect] at hh
  simp_rw [hh,← Finset.smul_sum]
  simpa only [hs] using F.complete s

theorem rowMap_negative (hs : s.card = R) (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ j, lossFactor R η w (F.sample j) •
      ((F.rowMap s j)ᴴ * wordPower (n-s.card) (damp w η) * F.rowMap s j) ≤
        wordPower n (damp w η) * subsetSym (wires T n) s := by
  let D := damp w η
  let H := masked sᶜ (CFC.sqrt D)
  have hd : 0 ≤ D := (damp_posDef hw ha (by linarith)).posSemidef.nonneg
  have hh := form_mono (F.negative s hs hw ha hb hr) H
  rw [symTotal_damp s hd] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    removeRow_damp s _ hd,F.rowMap_pull,smul_comm (lossFactor _ _ _ _),
    smul_comm (lossFactor _ _ _ _)]

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
