import Accuracy.TwoSidedCorrection.PairInput
import Accuracy.TwoSidedCorrection.ArmChannel
import QuantumSwitch.Stinespring.Yoshida.Processing

/-!
# One live input and n auxiliary Bell pairs for the common dilation

For the fixed product channel occurring in the Yoshida integral the
resulting operation is exactly the live isometry used in the proof.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Program Wires Finset
open scoped Kronecker

noncomputable section

set_option synthInstance.maxSize 4096

variable {T E : Type} {n : ℕ} [Fintype T] [Fintype E] [DecidableEq T] [DecidableEq E]

def bundleLive (n : ℕ) (T : Type) :
    (Words (n+1) T × Words n T) ≃ (Words n T × Words n T × T) where
  toFun p := ((extract T 0 p.1).2,p.2,(extract T 0 p.1).1)
  invFun p := ((extract T 0).symm (p.2.2,p.1),p.2.1)
  left_inv _ := by simp
  right_inv _ := by simp

def releaseLive (n : ℕ) (T E : Type) :
    (Words (n+1) (T × E) × Words n T) ≃ (T × LateOutput n T E) where
  toFun p :=
    let a := extract (T × E) 0 p.1
    (a.1.1,a.1.2,a.2,p.2)
  invFun p := ((extract (T × E) 0).symm ((p.1,p.2.1),p.2.2.1),p.2.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable [Nonempty T]

def packLive (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ) :
    ReferenceIsometry T (Words (n+1) T × Words n T) :=
  ⟨(pairInput T T n).submatrix (bundleLive n T) id, row_iso _ pairInput_iso⟩

theorem pack_entry (w : Words (n+1) T) (v : Words n T) (y : T) :
    (packLive T n).matrix (w,v) y =
      if w = (extract T 0).symm (y,v) then pairWeight T n else 0 := by
  change (if (extract T 0 w).2 = v ∧ (extract T 0 w).1 = y then pairWeight T n else 0) = _
  have he : (extract T 0 w).2 = v ∧ (extract T 0 w).1 = y ↔ w = (extract T 0).symm (y,v) := by
    rw [← Equiv.apply_eq_iff_eq (extract T 0), Equiv.apply_symm_apply, Prod.ext_iff, and_comm]
  simp only [he]

omit [Fintype E] [DecidableEq E] in
theorem packed_power (V : Matrix (T × E) T ℂ) (x y : T) (b : E)
    (u : Words n (T × E)) (v : Words n T) :
    (keep (Words n T) (power (n+1) V) * (packLive T n).matrix)
      ((extract (T × E) 0).symm ((x,b),u),v) y =
    V (x,b) y * lateVector n V (u,v) := by
  rw [keep_mul_apply]
  simp only [pack_entry, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, select_entry]
  have h := (extract T 0).apply_symm_apply (y,v)
  rw [extract_apply] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change ((extract T 0).symm (y,v)) 0 = y at h₁
  change (extract T 0).symm (y,v) ∘ (0 : Fin (n+1)).succAbove = v at h₂
  rw [h₁, h₂, lateVector_power, mul_assoc]

theorem late_matrix (V : Matrix (T × E) T ℂ) :
    (ReferenceIsometry.ofEquiv (releaseLive n T E)).matrix *
      (keep (Words n T) (power (n+1) V) * (packLive T n).matrix) = liveRun n V := by
  ext ⟨x,b,u,v⟩ y
  rw [rewire_mul_apply, liveRun_entry]
  exact packed_power V x y b u v

def liveIso (V : ReferenceIsometry T (T × E)) (n : ℕ) :
    ReferenceIsometry T (T × LateOutput n T E) :=
  ⟨liveRun n V.matrix, liveRun_iso V.isometry⟩

def lateChannel (n : ℕ) (D : Channel (Words (n+1) T) (Words (n+1) (T × E))) :
    Channel T (T × LateOutput n T E) :=
  Yoshida.process (Channel.ofReferenceIsometry (packLive T n))
    (Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv (releaseLive n T E))) D

theorem late_product (V : ReferenceIsometry T (T × E)) (n : ℕ) :
    lateChannel n (Yoshida.product V (n+1)) = Channel.ofReferenceIsometry (liveIso V n) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [lateChannel, Yoshida.process, Yoshida.product, iso_action]
  have h := comp_isometry
    (comp_isometry (iso_action (packLive T n))
      (prod_id_isometry (Words n T) (Words.tensorIso (fun _ : Fin (n+1) => V))))
    (iso_action (ReferenceIsometry.ofEquiv (releaseLive n T E))) X
  refine h.trans ?_
  change ((ReferenceIsometry.ofEquiv (releaseLive n T E)).matrix *
      (keep (Words n T) (power (n+1) V.matrix) * (packLive T n).matrix)) * X *
    ((ReferenceIsometry.ofEquiv (releaseLive n T E)).matrix *
      (keep (Words n T) (power (n+1) V.matrix) * (packLive T n).matrix))ᴴ = _
  rw [late_matrix]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Routing
