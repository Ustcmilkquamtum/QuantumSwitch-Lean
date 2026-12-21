import Accuracy.Optimal.Precision.RollPull

/-!
# A one-site test pulled back under the current bank configuration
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

open Moments Transcript

variable {R q : ℕ}

namespace Epoch

theorem step_fresh (E : Epoch k K) (F : E.Flow R)
    (U : CMatrix (Release k)) (D : CMatrix (Record k)) (m n : E.state R)
    (hm : (F m.1).pull U (fun _ => 1) =
      (Matrix.fromBlocks D 0 0 (0 : CMatrix Unit)) ⊗ₖ (1 : CMatrix ((E.bank m.1).bundle R))) :
    part (Iso.back (E.step F) (U ⊗ₖ (1 : CMatrix ((E.advance F).state R)))) m n =
      if m = n then effective D else 0 := by
  rw [← (E.advance F).value_one R,step_back]
  rcases m with ⟨i,m⟩
  rcases n with ⟨j,n⟩
  by_cases hij : i = j
  · subst j
    change (F i).pull U (fun _ => 1) = _ at hm
    ext ⟨r,a⟩ ⟨s,b⟩
    by_cases hrs : r = s
    · subst s
      by_cases hmn : m = n
      · subst n
        cases a <;> cases b <;> simp [part,Iso.perm,prior,hm,effective]
      · have he : (⟨i,m⟩ : E.state R) ≠ ⟨i,n⟩ := by simp [hmn]
        simp [part,Iso.perm,prior,hm,he,hmn]
    · have hh : (r,i) ≠ (s,i) := by simp [hrs]
      by_cases hmn : m = n <;>
        simp [part,Iso.perm,prior,hrs,effective,Matrix.blockDiagonal'_apply_ne _ _ _ hh,hmn]
  · have he : (⟨i,m⟩ : E.state R) ≠ ⟨j,n⟩ := by simp [hij]
    ext ⟨r,a⟩ ⟨s,b⟩
    have hh : (r,i) ≠ (s,j) := by simp [hij]
    simp [part,Iso.perm,prior,he,Matrix.blockDiagonal'_apply_ne _ _ _ hh]

end Epoch

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K)

/-- The unrestricted comb with both records exposed in chronological order. -/
def staged : PhysicalPlan C (S.campaign a) (S.start a) :=
  PhysicalPlan.ofTapes (S.identify (select q a)) C

def remembered : (S.staged C a).Memory :=
  fun s => S.saved (select q a) (atB s)

abbrev paid (c e : Bit) :=
  (S.staged C a).marks (S.remembered C a) S.B c e

variable (c e : Bit) (s : Fin q) (l m : Pair k)

theorem partB (n j : (S.staged C a).tapes.mid s) :
    part ((S.staged C a).bEffect (S.remembered C a) c e s l m) n j =
      if n = j then effective
        (bearing (((S.remembered C a) s).mid s n).By c e l m) else 0 := by
  rw [PhysicalPlan.bEffect_at]
  let W := S.openedMid (select q a) s
  apply W.epoch.step_fresh W.second
  change (routeB _ R).pull (bProbe ((S.saved (select q a) (atB s)).mid s n).By c e l m)
    (fun _ => 1) = _
  erw [S.saved_B]
  exact pull_bProbe _ _ _ _ _ _

theorem silentA (h : c ≠ e) (F : Frames k K) :
    Silent (boxA S.G S.O F) ((S.staged C a).aEffect S.B c e s l m) := by
  let W := S.opened (select q a) s.castSucc
  let V := W.first S s.isLt.le s.isLt.le (some a)
  apply silent_A S.G S.O F _ h
  have hm (i : W.epoch.hist) :
      Masked S.G c e ((V i).pull (aUnit K S.B c e l m) (fun _ => 1)) := by
    unfold V Window.first aUnit
    rw [pull_probe]
    exact masked_kronecker _ _ _ _ _
  have hh := W.epoch.step_masked V (aUnit K S.B c e l m) (fun _ => 1) S.G c e hm
  rw [Epoch.value_one] at hh
  exact hh

theorem by_trace (n : (S.staged C a).tapes.mid s) :
    (((S.remembered C a) s).mid s n).By.trace ≠ 0 := by
  let W := S.openedMid (select q a) s
  have h := S.trace (W.epoch.bank n.1) (W.allowed s.isLt s.isLt.le n.1)
  change ((S.saved (select q a) (atB s)).mid s n).By.trace ≠ 0
  erw [S.saved_B]
  intro hz
  change (W.epoch.bank n.1).By.trace = 0 at hz
  rw [hz,Complex.zero_re] at h
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  linarith

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
