import QuantumSwitch.Stinespring.Port.Measurement
import QuantumSwitch.Stinespring.ProgramProduct

/-!
# Retrieval from processed receiver ports

The known measurement does not interact with the channels on the receivers.
Its selected output is precisely the original receiver channel applied
after teleportation. The equality holds for any input program, including
programs entangled between the entire sender and receiver banks.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell

noncomputable section

variable {n : ℕ} {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (M : POVM (Fin n) (Sender T n))

private def insert (X : CMatrix T) (P : CMatrix (Words n T)) :
    MatrixMap (Words n Z) (T × Memory T Z n) where
  toFun Y := Matrix.kronecker X (Matrix.kronecker Y P)
  map_add' Y Y' := by
    ext ⟨x,u,p⟩ ⟨y,v,q⟩
    simp [Matrix.kronecker, mul_add, add_mul]
  map_smul' z Y := by
    ext ⟨x,u,p⟩ ⟨y,v,q⟩
    simp [Matrix.kronecker, mul_left_comm, mul_assoc]

theorem retrieve_basis (x y : T) (p q : Words n T) (Y : CMatrix (Words n Z)) :
    (retrieve M Z).map
      (Matrix.kronecker (Matrix.single x y 1) (Matrix.kronecker Y (Matrix.single p q 1))) =
      ∑ r, M.effects r (y,q) (x,p) • (select Z r).map Y := by
  let L : MatrixMap (Words n Z) Z :=
    (retrieve M Z).map.comp (insert (Matrix.single x y 1) (Matrix.single p q 1))
  let R : MatrixMap (Words n Z) Z :=
    ∑ r, M.effects r (y,q) (x,p) • (select Z r).map
  have h (u v : Words n Z) : L (Matrix.single u v 1) = R (Matrix.single u v 1) := by
    change (retrieve M Z).map
      (Matrix.kronecker (Matrix.single x y 1)
        (Matrix.kronecker (Matrix.single u v 1) (Matrix.single p q 1))) = _
    rw [← single_prod_eq_kronecker_single, ← single_prod_eq_kronecker_single, retrieve_single]
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply]
  have he : L Y = R Y := by
    rw [MatrixMap.map_eq_sum_single, MatrixMap.map_eq_sum_single R]
    simp_rw [h]
  exact he.trans (by simp only [R, LinearMap.sum_apply, LinearMap.smul_apply])

def onReceivers (A : Channel T Z) (n : ℕ) :
    Channel (Memory T T n) (Memory T Z n) :=
  (Words.parallel A n).prod (Channel.idChannel (Words n T))

theorem retrieve_commutes (A : Channel T Z) :
    (retrieve M Z).comp ((Channel.idChannel T).prod (onReceivers A n)) =
      A.comp (retrieve M T) := by
  apply Words.channel_eq_on_units
  rintro ⟨x,u,p⟩ ⟨y,v,q⟩
  rw [Wires.comp_map, Wires.comp_map, retrieve_single, single_prod_eq_kronecker_single,
    prod_map, onReceivers, single_prod_eq_kronecker_single, prod_id_map, idChannel_map]
  change (retrieve M Z).map (Matrix.kronecker (Matrix.single x y 1)
    (Matrix.kronecker ((Words.parallel A n).map (Matrix.single u v 1))
      (Matrix.single p q 1))) = _
  rw [retrieve_basis, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, select_parallel_single]

theorem retrieval (A : Channel T Z) (χ : State (Memory T T n)) :
    Program.decode (retrieve M Z) ((onReceivers A n).applyState χ) =
      A.comp (Program.decode (retrieve M T) χ) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  have h := congrArg (fun F : Channel (T × Memory T T n) Z =>
    F.map (Matrix.kronecker X χ.matrix)) (retrieve_commutes M A)
  rw [Wires.comp_map, Wires.comp_map, prod_map, idChannel_map] at h
  rw [Program.decode_map, Wires.comp_map, Program.decode_map]
  exact h

end

end QuantumSwitch.Port
