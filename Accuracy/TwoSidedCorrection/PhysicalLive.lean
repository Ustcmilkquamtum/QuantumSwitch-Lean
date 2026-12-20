import Accuracy.TwoSidedCorrection.EarlySample

/-!
# Live input and late auxiliary inputs

The purified late call returns one live register and the late program.
All early program registers remain spectators of this operation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Finset Ports
open scoped Kronecker

noncomputable section

variable {T E α β σ r τ κ η : Type} {n : ℕ}
  [Fintype T] [Fintype E] [Fintype α] [Fintype β] [Fintype σ] [Fintype r] [Fintype τ]
  [Fintype κ] [Fintype η] [DecidableEq T] [DecidableEq E] [DecidableEq α] [DecidableEq β]
  [DecidableEq σ] [DecidableEq r] [DecidableEq τ] [DecidableEq κ] [DecidableEq η]

abbrev LateOutput (n : ℕ) (T E : Type) := E × Late n T E
abbrev FinalSpare (n : ℕ) (T E : Type) := LateOutput n T E × Visible n T

def liveRun (n : ℕ) (V : Matrix (T × E) T ℂ) :=
  spectator T (single E (lateVector n V)) * V

def livePhysical (n : ℕ) (V : Matrix (T × E) T ℂ) :
    Matrix (T × FinalSpare n T E) (T × EarlyInput n T) ℂ :=
  attach (Visible n T) (live (liveRun n V))

theorem liveRun_iso [Nonempty T] {V : Matrix (T × E) T ℂ} (hv : Vᴴ * V = 1) :
    (liveRun n V)ᴴ * liveRun n V = 1 :=
  iso_mul (spectator_isometry (single_isometry (lateVector_normalized V hv))) hv

theorem liveRun_entry (V : Matrix (T × E) T ℂ) (x y : T) (b : E) (v : Late n T E) :
    liveRun n V (x,b,v) y = V (x,b) y * lateVector n V v := by
  simp [liveRun, spectator, single, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, mul_comm]

theorem livePhysical_eq (V : Matrix (T × E) T ℂ) :
    attach (Visible n T) (parallel (Late n T E) V) *
      spectator T (writeLate n T (lateVector n V)) = livePhysical n V := by
  ext ⟨x,⟨b,v⟩,u⟩ ⟨y,_,w⟩
  simp [livePhysical, live, attach, parallel, writeLate, ket, spectator, Matrix.mul_apply,
    Fintype.sum_prod_type, liveRun_entry, Matrix.one_apply, mul_ite, ite_mul, sum_ite_irrel]

theorem attach_record (V : Matrix (T × β) (T × α) ℂ) (w : Matrix η κ ℂ) :
    spectator T (spectator β w) * attach κ V =
      attach η V * spectator T (spectator α w) := by
  ext ⟨x,b,u⟩ ⟨y,a,v⟩
  simp [attach, spectator, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, sum_ite_irrel, mul_comm]

theorem liftRead_spectator (F : Matrix τ (T × σ) ℂ) (w : Matrix β α ℂ) :
    spectator (τ × r) w * liftRead α r F =
      liftRead β r F * withPorts σ r (spectator T w) := by
  ext ⟨⟨a,i⟩,u⟩ ⟨⟨x,v,s⟩,j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, liftRead_entry, spectator, withPorts, liftU,
    block, Matrix.one_apply, ite_mul, mul_ite, sum_ite_irrel, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Program
