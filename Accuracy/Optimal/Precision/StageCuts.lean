import Accuracy.Optimal.Precision.TwoStage

/-!
# The increasing projection family and both kinds of site
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace TwoStage

variable {q : ℕ} {X : Type} [Fintype X] (P : TwoStage q X)

theorem cut_adjoint (n : ℕ) : (P.cut n)ᴴ = P.cut n := by
  unfold cut
  split
  · dsimp
    split <;> simp
  · simp

theorem chain_cut {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {U : Matrix X I ℂ} (hu : Uᴴ * U = 1) (M : Matrix I J ℂ) :
    U * Uᴴ * (U * M * (U * M)ᴴ) = U * M * (U * M)ᴴ := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,Matrix.mul_assoc]

theorem cut_sq (n : ℕ) : P.cut n * P.cut n = P.cut n := by
  unfold cut
  split
  · dsimp
    split
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.suffix _)ᴴ,P.suffix_iso,Matrix.one_mul]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.between _)ᴴ,P.between_iso,Matrix.one_mul]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc P.finishᴴ,P.isoEnd,Matrix.one_mul]

theorem cases_time (n : ℕ) :
    2*q ≤ n ∨ (∃ i : Fin q, n = atA i) ∨ (∃ i : Fin q, n = atB i) := by
  by_cases hn : 2*q ≤ n
  · exact Or.inl hn
  have hi : n/2 < q := by omega
  by_cases he : n%2 = 0
  · exact Or.inr (Or.inl ⟨⟨_,hi⟩,by change n = 2*(n/2); omega⟩)
  · exact Or.inr (Or.inr ⟨⟨_,hi⟩,by change n = 2*(n/2)+1; omega⟩)

theorem cut_next (n : ℕ) : P.cut (n+1) * P.cut n = P.cut n := by
  rcases cases_time (q := q) n with h|⟨s,rfl⟩|⟨s,rfl⟩
  · rw [P.cut_after (Nat.le_succ_of_le h),← P.cut_after h,P.cut_sq]
  · change P.cut (atB s) * P.cut (atA s) = _
    rw [P.cut_A,P.cut_mid,P.suffix_cast]
    exact chain_cut (P.between_iso s) _
  · rw [P.cut_B,P.cut_mid,between]
    exact chain_cut (P.suffix_iso s.succ) _

theorem cut_nest (s t : ℕ) (h : s ≤ t) : P.cut t * P.cut s = P.cut s := by
  induction t,h using Nat.le_induction with
  | base => exact P.cut_sq s
  | succ t _ ih =>
    calc
      _ = P.cut (t+1) * (P.cut t * P.cut s) := by rw [ih]
      _ = _ := by rw [← Matrix.mul_assoc,P.cut_next,ih]

def filtration : Filtration X where
  cut := P.cut
  self := P.cut_adjoint
  nest := P.cut_nest

def siteA (s : Fin q) : P.filtration.Site (atA s) (P.A s) where
  before := P.suffix s.castSucc
  after := P.between s
  isoBefore := P.suffix_iso _
  isoAfter := P.between_iso _
  prior := P.cut_A s
  later := P.cut_mid s
  ordinary := (P.suffix_cast s).symm

def siteB (s : Fin q) : P.filtration.Site (atB s) (P.B s) where
  before := P.between s
  after := P.suffix s.succ
  isoBefore := P.between_iso _
  isoAfter := P.suffix_iso _
  prior := P.cut_mid s
  later := P.cut_B s
  ordinary := rfl

end TwoStage

end QuantumSwitch.Accuracy.Optimal.Precision
