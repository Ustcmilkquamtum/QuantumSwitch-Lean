import QuantumSwitch.Stinespring.Reference.Provider
import Mathlib.Data.Finset.Option

/-!
# One extra named slot for the user's intervention

The special name is none. All other names are ordinary oracle slots.
To compare a slot with a user who has private memory, use every matrix
block of that user's operation, including off-diagonal blocks. The blocks
need not themselves be channels.
-/

open QIT Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch

open Circuit JointReference

namespace Provider

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X T W : Register} {Ω : Finset S}

def linear {X : Register} {Ω : Finset S} (c : Provider p T W X Ω)
    (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P)) :
    MatrixMap (X × R) (W × P) :=
  match c with
  | handoff H D next =>
    ((extend P (next.run A)).comp (intervene H M)).comp (extend R D.map)
  | query s _ K next => (next.linear A R P M).comp (extend R (extend K (A s)))
  | branch N next => ∑ i, ((next i).linear A R P M).comp (extend R (N.op i))

theorem linear_joint (c : Provider p T W X Ω)
    (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    c.linear (fun s => (A s).map) R P M.map = (c.joint A R P M).map := by
  induction c with
  | handoff H D next => exact (joint_handoff A R P M H D next).symm
  | query s hs K next ih => rw [linear, ih, joint_query]
  | branch N next ih =>
    rw [linear, joint_branch]
    exact Finset.sum_congr rfl fun i _ => by rw [ih]

end Provider

namespace Intervention

variable {X Y T W R P : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]

def block (M : MatrixMap (W × R) (T × P)) (r s : R) (u v : P) : MatrixMap W T where
  toFun ρ := cut (M (ρ ⊗ₖ single r s 1)) u v
  map_add' ρ σ := by
    rw [Matrix.add_kronecker, map_add]
    rfl
  map_smul' z ρ := by
    rw [Matrix.smul_kronecker, map_smul]
    rfl

theorem block_entry (M : MatrixMap (W × R) (T × P)) (r s : R) (u v : P)
    (ρ : CMatrix W) (x y : T) :
    block M r s u v ρ x y = M (ρ ⊗ₖ single r s 1) (x,u) (y,v) := rfl

theorem block_inj {L M : MatrixMap (W × R) (T × P)}
    (h : ∀ (r s : R) (u v : P), block L r s u v = block M r s u v) :
    L = M := by
  apply MatrixMap.choi_inj
  ext ⟨⟨x,r⟩,t,u⟩ ⟨⟨y,s⟩,w,v⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single]
  exact congrArg (fun B : MatrixMap W T => B (single x y 1) t w) (h r s u v)

theorem block_pre (M : MatrixMap (W × R) (T × P)) (D : MatrixMap X W)
    (r s : R) (u v : P) :
    block (M.comp (extend R D)) r s u v = (block M r s u v).comp D := by
  apply LinearMap.ext
  intro ρ
  ext x y
  have h := MatrixMap.kron_apply_kronecker D (Channel.idChannel R).map ρ (single r s 1)
  rw [Circuit.id_apply] at h
  rw [LinearMap.comp_apply, block_entry, block_entry, LinearMap.comp_apply]
  exact congrArg (fun B => M B (x,u) (y,v)) h

theorem block_post (M : MatrixMap (W × R) (T × P)) (D : MatrixMap T Y)
    (r s : R) (u v : P) :
    block ((extend P D).comp M) r s u v = D.comp (block M r s u v) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [block_entry, LinearMap.comp_apply, extend_apply]
  rfl

theorem block_sum {ι : Type} [Fintype ι] (M : ι → MatrixMap (W × R) (T × P))
    (r s : R) (u v : P) :
    block (∑ i, M i) r s u v = ∑ i, block (M i) r s u v := by
  apply LinearMap.ext
  intro ρ
  ext x y
  simp only [block_entry, LinearMap.sum_apply, Matrix.sum_apply]

theorem block_intervene (H : Type) [Fintype H] [DecidableEq H]
    (M : MatrixMap (W × R) (T × P)) (r s : R) (u v : P) :
    block (intervene H M) r s u v = extend H (block M r s u v) := by
  apply LinearMap.ext
  intro ρ
  ext x y
  rw [block_entry, intervene_apply, extend_apply, block_entry]
  rfl

end Intervention
end QuantumSwitch
