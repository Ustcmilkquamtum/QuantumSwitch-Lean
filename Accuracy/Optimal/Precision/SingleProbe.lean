import Accuracy.Optimal.Precision.Expectations
import Accuracy.Optimal.Precision.SumStep

/-!
# Suffix contraction followed by the average at the marked slot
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
open Moments Recording

variable {q R : ℕ}

def lone {D : Type} [DecidableEq D] (s : Fin q) (M : CMatrix D) :=
  update (fun _ => (1 : CMatrix D)) s M

theorem cut_lone_before {D : Type} [DecidableEq D] (s : Fin q) (M : CMatrix D)
    (t : Fin (q+1)) (ht : t.val ≤ s.val) :
    cut (lone s M) t = fun _ => 1 := by
  funext i
  unfold cut lone
  exact update_of_ne (show (⟨i.val, by omega⟩ : Fin q) ≠ s by intro he; have hv := congrArg Fin.val he; dsimp at hv; omega) _ _

theorem kernel_cut {D : Type} (M : Fin q → CMatrix D) (s : Fin q) (h g : Path D q) :
    kernel (cut M s.succ) (cut h s.succ) (cut g s.succ) =
      kernel (cut M s.castSucc) (cut h s.castSucc) (cut g s.castSucc) * M s (h s) (g s) := by
  change (∏ i : Fin (s.val+1), cut M s.succ i (cut h s.succ i) (cut g s.succ i)) = _
  rw [Fin.prod_univ_castSucc]
  rfl

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)

def select (q : ℕ) (a : Tag K) : Fin q → Option (Tag K) := fun _ => some a

def marked (s : Fin q) (p r : Pair k) (a : Tag K) : Probes k q :=
  lone s (S.adjustProbe a (unit p r))

theorem lone_mark (s : Fin q) (p r : Pair k) (a : Tag K) (h g : History k K q) :
    S.expect (select q a) s.succ (S.marked s p r a) (fun _ => 1) h g =
      S.expect (select q a) s.castSucc (fun _ => 1)
        (S.evaluateAt (some a) (S.adjustProbe a (unit p r)) (fun _ => 1) (h s) (g s)) h g := by
  rw [expect_succ,marked,lone,update_self]
  unfold expect
  rw [show cut (update (fun _ => 1) s (S.adjustProbe a (unit p r))) s.castSucc =
    cut (fun _ => 1) s.castSucc from cut_lone_before _ _ _ le_rfl]
  rfl

theorem sum_mark (s : Fin q) (p r : Pair k) (t : Fin (q+1)) (h g : History k K q) :
    (∑ a, S.expect (select q a) t (S.marked s p r a) (fun _ => 1) h g) =
      (K:ℂ)^2 * kernel (cut (lone s (single S.G p r)) t) (cut h t) (cut g t) := by
  induction t using Fin.induction with
  | zero =>
    have he (a : Tag K) :
        S.expect (select q a) 0 (S.marked s p r a) (fun _ => 1) h g = 1 := by
      rw [expect_zero,Matrix.one_apply_eq]
    have hl : kernel (cut (lone s (single S.G p r)) 0) (cut h 0) (cut g 0) = 1 := by
      change (∏ i : Fin 0, cut (lone s (single S.G p r)) 0 i (cut h 0 i) (cut g 0 i)) = 1
      simp
    rw [hl]
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Tag,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_one,sq]
  | succ j ih =>
    rw [kernel_cut]
    by_cases hj : j = s
    · subst j
      simp_rw [lone_mark]
      rw [cut_lone_before s _ s.castSucc le_rfl,kernel_one,Matrix.one_apply,lone,update_self]
      rw [S.sum_expect (select q) s.castSucc _ _ (fun D hD => S.sum_evaluate D hD p r (h s) (g s))]
      ring
    · have he (a : Tag K) :
          S.expect (select q a) j.succ (S.marked s p r a) (fun _ => 1) h g =
          (1 : CMatrix (PairEnv k K)) (h j) (g j) *
            S.expect (select q a) j.castSucc (S.marked s p r a) (fun _ => 1) h g := by
        have hu : cut (S.marked s p r a) j.succ (Fin.last j.val) = 1 := by
          rw [cut_new,marked,lone,update_of_ne hj]
        simp only [expect,Window.memory,Epoch.value_one]
        erw [inspect_last _ _ _ hu,cut_new,cut_new,cut_drop,cut_drop,cut_drop]
        rfl
      simp_rw [he]
      rw [← Finset.mul_sum,ih,show lone s (single S.G p r) j = 1 from update_of_ne hj _ _]
      ring

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
