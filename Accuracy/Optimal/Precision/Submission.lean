import Accuracy.Optimal.Precision.Helper

/-!
# The helper branch with and without a tilt

Only the addressed memory can change. A test and its matching
helper use exactly the same filtered amplitude.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 2048

variable [NeZero k] {R : ℕ} {η : ℝ}

namespace Bank

variable (D : Bank k K) (i : Key K) (c b : Bit) (A : CMatrix (Record k))

abbrev after (R : ℕ) (i : Key K) (o : D.Outcome R i) := (D.change i o).bundle R

def deliver (o : D.Outcome R i) :
    Matrix (Fin k × D.after R i o) (Raw k × D.bundle R) ℂ :=
  Helper.send (choosePair c b A) (D.submit i o)

theorem deliver_exact
    (h : Accepted ((D i).active (shrinks i)) c b A)
    (W : CMatrix (D.bundle R))
    (U : ∀ o : D.Outcome R i, CMatrix (D.after R i o))
    (hs : ∑ o, Iso.back (D.submit i o) (U o) = (D i).active (shrinks i) ⊗ₖ W) :
    (∑ o : D.Outcome R i,
      Iso.back (D.deliver i c b A o) ((1 : CMatrix (Fin k)) ⊗ₖ U o)) =
      ((choosePair c b A)ᴴ * choosePair c b A) ⊗ₖ W := by
  unfold deliver
  rw [Helper.send_back (L := D.after R i),hs,Helper.before_back,accepted_take h]

theorem deliver_complete (hr : 0 < R)
    (h : Accepted ((D i).active (shrinks i)) c b A) :
    ∑ o : D.Outcome R i, (D.deliver i c b A o)ᴴ * D.deliver i c b A o =
       ((choosePair c b A)ᴴ * choosePair c b A) ⊗ₖ (1 : CMatrix (D.bundle R)) := by
  have hs : ∑ o : D.Outcome R i, Iso.back (D.submit i o) (1 : CMatrix (D.after R i o)) =
      (D i).active (shrinks i) ⊗ₖ (1 : CMatrix (D.bundle R)) := by
    simp only [Iso.back_identity]
    exact D.submit_complete hr _
  have he := D.deliver_exact i c b A h _ _ hs
  simpa only [Matrix.one_kronecker_one,Iso.back_identity] using he

variable (T : Tilt k K)

theorem deliver_pass (hr : 0 < R)
    (h : Accepted ((D i).active (shrinks i)) c b A)
    (hu : T.use i = false) (η : ℝ) :
    ∑ o : D.Outcome R i, Iso.back (D.deliver i c b A o)
      ((1 : CMatrix (Fin k)) ⊗ₖ T.value (D.change i o) R η) =
       ((choosePair c b A)ᴴ * choosePair c b A) ⊗ₖ T.value D R η :=
  D.deliver_exact i c b A h _ _ (T.submit_exact D hr i hu η)

theorem deliver_selected (hr : k ≤ R) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (h : Accepted ((D i).active (shrinks i)) c b A) (hu : T.use i) :
    ∑ o : D.Outcome R i, Iso.back (D.deliver i c b A o)
      ((1 : CMatrix (Fin k)) ⊗ₖ T.value (D.change i o) R η) ≤
        Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ damp (T.w i) η) ⊗ₖ
          T.value D R η := by
  rw [T.active i hu] at h
  change Accepted (D i).alive.Q c b A at h
  have ht := Helper.send_le (L := D.after R i) (choosePair c b A)
    (D.submit i) (fun o => T.value (D.change i o) R η) (T.submit_tilted D hr ha hb i hu)
  rw [accepted_damp h (D i).alive.proj] at ht
  exact ht

theorem deliver_le (hr : k ≤ R) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (h : Accepted ((D i).active (shrinks i)) c b A) :
    ∑ o : D.Outcome R i, Iso.back (D.deliver i c b A o)
      ((1 : CMatrix (Fin k)) ⊗ₖ T.value (D.change i o) R η) ≤
        ((choosePair c b A)ᴴ * choosePair c b A) ⊗ₖ T.value D R η := by
  have hp := (NeZero.pos k).trans_le hr
  cases hu : T.use i
  · exact (D.deliver_pass i c b A T hp h hu η).le
  · refine (D.deliver_selected i c b A T hr ha hb h hu).trans ?_
    refine Iso.right_mono ?_ (zero_le_one.trans (T.lower D hp ha hb))
    have hm : damp (T.w i) η ≤ 1 := sub_le_self _ (smul_nonneg ha (ray_nonneg _))
    have he := Iso.back_mono (choosePair c b A)
      (Iso.left_mono (zero_le_one (α := CMatrix (Fin k))) hm)
    rw [Matrix.one_kronecker_one,Iso.back_identity] at he
    exact he

end Bank

end QuantumSwitch.Accuracy.Optimal.Precision
