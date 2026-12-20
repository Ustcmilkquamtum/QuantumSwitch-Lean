import QuantumSwitch.Young.Bell.Induced
import QuantumSwitch.Young.Bell.SwapTrace

/-! # Bell insertion on the direct sum over all vacancies -/

open Matrix Equiv QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

abbrev Domain := Vacant n (Words n T)
abbrev codomain := T × Words (n+1) T

def arm (r : Fin (n+1)) : Matrix (codomain T n) (Words n T) ℂ :=
  onPorts T (n+1) (shift r) * lastPort T n

def assembly : Matrix (codomain T n) (Domain T n) ℂ :=
  Matrix.of fun a b => arm T n b.1 a b.2

abbrev action := induced (wires T n)

theorem action_unitary : UnitaryRep (action T n) := induced_unitary (wires_unitary T n)

def gram : CMatrix (Domain T n) := (assembly T n)ᴴ * assembly T n

variable {n T}

theorem arm_last : arm T n (Fin.last n) = lastPort T n := by
  rw [arm,shift_last,map_one,Matrix.one_mul]

theorem arm_J (r : Fin (n+1)) :
    ∃ e : Words n T ≃ Rest T r, ∀ a b, arm T n r a b = J T r a (e b) := by
  suffices ∀ s, shift r (Fin.last n) = s →
      ∃ e : Words n T ≃ Rest T s, ∀ a b, arm T n r a b = J T s a (e b) from
    this r (shift_first r)
  rintro _ rfl
  refine ⟨(remaining T n).symm.trans (relabel T (shift r) (Fin.last n)),?_⟩
  intro a b
  exact onPorts_J (shift r) (Fin.last n) a ((remaining T n).symm b)

theorem assembly_embed (r : Fin (n+1)) :
    assembly T n * embed (Words n T) r = arm T n r := by
  ext i j
  rw [mul_embed]
  rfl

theorem assembly_output :
    assembly T n * (assembly T n)ᴴ = Γ T (n+1) := by
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Γ,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨e,he⟩ := arm_J (T := T) r
  rw [Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro w
  rw [conjTranspose_apply,conjTranspose_apply]
  exact congrArg₂ (· * ·) (he a w) (congrArg star (he b w))

theorem arm_action (g : Perm (Fin (n+1))) (r : Fin (n+1)) :
    onPorts T (n+1) g * arm T n r = arm T n (g r) * wires T n (occupied g r) := by
  rw [arm,arm,← Matrix.mul_assoc,← map_mul,← shift_occupied,map_mul,Matrix.mul_assoc,
    lastPort_map,Matrix.mul_assoc]

theorem assembly_action (g : Perm (Fin (n+1))) :
    onPorts T (n+1) g * assembly T n = assembly T n * action T n g := by
  apply ext_embed
  intro r
  rw [Matrix.mul_assoc,assembly_embed,Matrix.mul_assoc,induced_embed,← Matrix.mul_assoc,
    assembly_embed,arm_action]

theorem gram_action (g : Perm (Fin (n+1))) : Commute (gram T n) (action T n g) := by
  have he := congrArg Matrix.conjTranspose (assembly_action (T := T) g⁻¹)
  rw [conjTranspose_mul,conjTranspose_mul,onPorts_unitary T (n+1),
    action_unitary T n,inv_inv] at he
  unfold Commute SemiconjBy gram
  rw [Matrix.mul_assoc,← assembly_action,← Matrix.mul_assoc,he,Matrix.mul_assoc]

end QuantumSwitch.Young.Bell
