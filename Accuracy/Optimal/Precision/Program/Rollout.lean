import Accuracy.Optimal.Precision.Program.Weighted
import Accuracy.Optimal.Precision.Transcript

/-! # Lifting one weighted query to both chronological tapes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Transcript
variable {X Y M N : Register} {S T : Type} [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T] (e : T ≃ S × Release k)
  (D : Env k K → Matrix Y X ℂ) (I : ADevice k K M N)

def lift (S : Type) [DecidableEq S] (X : Register) {M : Register} (V : CMatrix M) :
    CMatrix (S × X × M) :=
  (1 : CMatrix S) ⊗ₖ ((1 : CMatrix X) ⊗ₖ V)

omit [Fintype S] [Fintype T] in
theorem record_lift (Y : Register) (V : CMatrix N) :
    lift T Y V = Iso.perm (lift S Y (M := Register.of (Release k × N))
      ((1 : CMatrix (Release k)) ⊗ₖ V)) (record e Y N) (record e Y N) := by
  ext ⟨t,y,m⟩ ⟨u,z,n⟩
  have h : t = u ↔ (e t).1 = (e u).1 ∧ (e t).2 = (e u).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  simp [lift,Matrix.one_apply,Iso.perm,record,h,ite_and,ite_mul,mul_ite]
  split_ifs <;> simp_all

theorem rollout_bound {A : CMatrix M} {B : CMatrix N}
    (h : Iso.back (Live.process (N := Register.of (Release k × N)) D I)
      ((1 : CMatrix Y) ⊗ₖ ((1 : CMatrix (Release k)) ⊗ₖ B)) ≤
        (1 : CMatrix X) ⊗ₖ A) :
    Iso.back (rollout e D I) (lift T Y B) ≤ lift S X A := by
  rw [record_lift e,rollout,Iso.back_perm,lift,Iso.back_kronecker,Iso.back_one (by simp)]
  exact Iso.left_mono zero_le_one h

theorem rollout_A {A : CMatrix M} {B : CMatrix N}
    (hd : ∑ i, (D i)ᴴ * D i = 1)
    (hi : Iso.back I ((1 : CMatrix (Release k)) ⊗ₖ B) ≤ (1 : CMatrix (Env k K)) ⊗ₖ A) :
    Iso.back (rollout e D I) (lift T Y B) ≤ lift S X A :=
  rollout_bound e D I (Live.process_le (N := Register.of (Release k × N)) hd hi)

theorem rollout_B {A : CMatrix M} {B : CMatrix N} {W : CMatrix (Env k K)}
    (hd : weighted D W ≤ 1) (ha : 0 ≤ A)
    (hi : Iso.back I ((1 : CMatrix (Release k)) ⊗ₖ B) ≤ W ⊗ₖ A) :
    Iso.back (rollout e D I) (lift T Y B) ≤ lift S X A :=
  rollout_bound e D I (process_le (N := Register.of (Release k × N)) hd ha hi)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
