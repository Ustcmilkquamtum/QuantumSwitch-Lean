import QuantumSwitch.Stinespring.Port.PGM
import QuantumSwitch.Stinespring.Port.Fidelity

/-!
# Unitary symmetry of the port measurement

We check the intertwining relation on Bell insertions. The input system
rotates by the conjugate matrix and all senders by the original matrix.
The completed square-root measurement commutes with this action.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young.Bell
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

abbrev Rotation (T : Type) [Fintype T] [DecidableEq T] := Matrix.unitaryGroup T ℂ

def bar (U : Rotation T) : CMatrix T := U.valᴴᵀ

def pairAction (U : Rotation T) : CMatrix (T × T) := bar U ⊗ₖ U.val

def action (U : Rotation T) (n : ℕ) : CMatrix (Sender T n) :=
  bar U ⊗ₖ Words.tensor (fun _ : Fin n => U.val)

def onRest (U : Rotation T) (r : Fin n) : CMatrix (Rest T r) :=
  Matrix.of fun u v => ∏ j, U.val (u j) (v j)

theorem action_adjoint (U : Rotation T) (n : ℕ) :
    (action U n)ᴴ = action U⁻¹ n := by
  rw [action, action, Matrix.conjTranspose_kronecker, Words.tensor_adjoint]
  have hb : (bar U)ᴴ = bar U⁻¹ := by
    ext x y
    change star (star (U.val y x)) = star (star (U.val y x))
    rfl
  rw [hb]
  rfl

theorem rest_adjoint (U : Rotation T) (r : Fin n) : (onRest U r)ᴴ = onRest U⁻¹ r := by
  ext u v
  change star (∏ j, U.val (v j) (u j)) = ∏ j, star (U.val (v j) (u j))
  rw [star_prod]

theorem rest_unitary (U : Rotation T) (r : Fin n) : (onRest U r)ᴴ * onRest U r = 1 := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  ext u v
  rw [Matrix.mul_apply]
  simp only [onRest, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (x : T) => star (U.val x (u j)) * U.val x (v j))]
  have hm (j : {i // i ≠ r}) : (∑ x, star (U.val x (u j)) * U.val x (v j)) =
      (1 : CMatrix T) (u j) (v j) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun h (u j)) (v j)
  simp only [hm, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies,
    funext_iff]

theorem action_split (U : Rotation T) (r : Fin n) (x y a b : T) (u v : Rest T r) :
    action U n (x,fill r a u) (y,fill r b v) =
      pairAction U (x,a) (y,b) * onRest U r u v := by
  change star (U.val x y) * (∏ i, U.val (fill r a u i) (fill r b v i)) = _
  rw [prod_split r]
  simp only [fill_self, fill_rest, pairAction, bar, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, onRest, Matrix.of_apply, mul_assoc]

theorem action_insert (U : Rotation T) (r : Fin n) :
    action U n * J T r = J T r * onRest U r := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  ext ⟨x,w⟩ k
  obtain ⟨⟨a,u⟩,rfl⟩ := (pick T r).symm.surjective w
  change (action U n * J T r) (x,fill r a u) k = _
  rw [mul_J]
  simp_rw [action_split, pairAction, Matrix.kronecker_apply]
  rw [← Finset.sum_mul]
  have hs : (∑ y, bar U x y * U.val a y) = (1 : CMatrix T) a x := by
    simpa only [bar, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      using congrFun (congrFun hu a) x
  rw [hs]
  change _ = (J T r * onRest U r) (x,fill r a u) k
  by_cases hx : x = a <;> simp [Matrix.mul_apply, Matrix.one_apply, hx, eq_comm, ite_mul]

theorem action_projector (U : Rotation T) (r : Fin n) :
    Commute (J T r * (J T r)ᴴ) (action U n) := by
  have h := congrArg Matrix.conjTranspose (action_insert U⁻¹ r)
  rw [Matrix.conjTranspose_mul, action_adjoint, inv_inv, Matrix.conjTranspose_mul,
    rest_adjoint, inv_inv] at h
  unfold Commute SemiconjBy
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← action_insert, Matrix.mul_assoc]

theorem gamma_action (U : Rotation T) (n : ℕ) : Commute (Γ T n) (action U n) := by
  unfold Commute SemiconjBy
  rw [Γ, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (action_projector U r).eq

theorem effect_action (U : Rotation T) (r : Fin n) : Commute (effect T n r) (action U n) := by
  have hi := inverse_commute (gamma_action U n)
  have hk := kernel_commute (gamma_action U n)
  have hm := (hi.mul_left (action_projector U r)).mul_left hi
  unfold Commute SemiconjBy
  rw [effect, Matrix.add_mul, Matrix.mul_add, hm.eq, Matrix.smul_mul, Matrix.mul_smul, hk.eq]

end

end QuantumSwitch.Port
