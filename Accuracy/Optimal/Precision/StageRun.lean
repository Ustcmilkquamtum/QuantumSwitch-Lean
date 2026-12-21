import Accuracy.Optimal.Precision.StageCuts

/-!
# Arbitrary partial runs and one modified site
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

abbrev First := (s : Fin q) → Matrix (P.mid s) (P.live s.castSucc) ℂ
abbrev Second := (s : Fin q) → Matrix (P.live s.succ) (P.mid s) ℂ

variable (M : P.First) (N : P.Second) (v : P.live 0 → ℂ)

def run : (t : Fin (q+1)) → P.live t → ℂ :=
  Fin.induction (motive := fun t => P.live t → ℂ)
    v (fun s u => N s *ᵥ (M s *ᵥ u))

theorem run_step (s : Fin q) :
    P.run M N v s.succ = N s *ᵥ (M s *ᵥ P.run M N v s.castSucc) := by
  rw [run,Fin.induction_succ]

abbrev result := P.finish *ᵥ P.run M N v (Fin.last q)

def output := P.suffix 0 *ᵥ v

theorem run_weight (s : Fin (q+1)) :
    weight (P.run P.A P.B v s) = weight v := by
  induction s using Fin.induction with
  | zero => rfl
  | succ i ih => rw [run_step,iso_weight (P.isoB i),iso_weight (P.isoA i),ih]

theorem output_weight : weight (P.output v) = weight v :=
  iso_weight (P.suffix_iso 0) v

theorem prior_agree (t : Fin (q+1))
    (h : ∀ i : Fin q, i.val < t.val → M i = P.A i ∧ N i = P.B i) :
    P.run M N v t = P.run P.A P.B v t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ s ih =>
    have hs := h s (Nat.lt_succ_self s.val)
    rw [run_step,run_step,hs.1,hs.2,ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem later_agree (t : Fin (q+1))
    (h : ∀ i : Fin q, t.val ≤ i.val → M i = P.A i ∧ N i = P.B i) :
    P.result M N v = P.suffix t *ᵥ P.run M N v t := by
  induction t using Fin.reverseInduction with
  | last => rw [suffix_last]
  | cast s ih =>
    have hs := h s le_rfl
    rw [ih (fun i hi => h i (Nat.le_of_succ_le hi)),run_step,hs.1,hs.2,suffix_cast,between,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem result_output : P.result P.A P.B v = P.output v :=
  P.later_agree _ _ _ 0 (fun _ _ => ⟨rfl,rfl⟩)

theorem output_at (s : Fin (q+1)) :
    P.output v = P.suffix s *ᵥ P.run P.A P.B v s := by
  rw [← result_output]
  exact P.later_agree _ _ _ s (fun _ _ => ⟨rfl,rfl⟩)

theorem initial : P.filtration.Past 0 (P.output v) := by
  change P.cut (2*(0 : Fin (q+1)).val) *ᵥ (P.suffix 0 *ᵥ v) = P.suffix 0 *ᵥ v
  rw [cut_before,Matrix.mulVec_mulVec,Matrix.mul_assoc,suffix_iso,Matrix.mul_one]

theorem altered (s : Fin q) (h : ∀ i, i ≠ s → M i = P.A i ∧ N i = P.B i) :
    P.result M N v =
      P.suffix s.succ *ᵥ (N s *ᵥ (M s *ᵥ P.run P.A P.B v s.castSucc)) := by
  rw [P.later_agree M N v s.succ
      (fun i hi => h i (ne_of_gt (show s < i from hi))),run_step,
    P.prior_agree M N v s.castSucc (fun i hi => h i (ne_of_lt (show i < s from hi)))]

theorem altered_A (s : Fin q)
    (h : ∀ i, i ≠ s → M i = P.A i ∧ N i = P.B i) (hn : N s = P.B s) :
    P.result M N v = (P.siteA s).insert (M s) *ᵥ P.output v := by
  rw [P.altered M N v s h,hn,P.output_at v s.castSucc]
  change _ = (P.siteA s).insert _ *ᵥ ((P.siteA s).before *ᵥ _)
  rw [Matrix.mulVec_mulVec _ ((P.siteA s).insert _),Filtration.Site.insert_before]
  simp only [siteA,between,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem altered_B (s : Fin q)
    (h : ∀ i, i ≠ s → M i = P.A i ∧ N i = P.B i) (hm : M s = P.A s) :
    P.result M N v = (P.siteB s).insert (N s) *ᵥ P.output v := by
  rw [P.altered M N v s h,hm,P.output_at v s.castSucc,suffix_cast,← Matrix.mulVec_mulVec]
  change _ = (P.siteB s).insert _ *ᵥ ((P.siteB s).before *ᵥ _)
  rw [Matrix.mulVec_mulVec _ ((P.siteB s).insert _),Filtration.Site.insert_before,
    ← Matrix.mulVec_mulVec]
  rfl

end TwoStage

end QuantumSwitch.Accuracy.Optimal.Precision
