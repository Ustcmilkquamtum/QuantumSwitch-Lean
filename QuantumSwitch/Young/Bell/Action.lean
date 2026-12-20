import QuantumSwitch.Young.Tensor
import QuantumSwitch.Young.Bell.Isometry

/-! # Permutation action on the occupied and vacant ports -/

open QIT Equiv Matrix
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def move (g : Perm (Fin n)) (r : Fin n) :
    {j : Fin n // j ≠ r} ≃ {j : Fin n // j ≠ g r} where
  toFun j := ⟨g j, g.injective.ne j.2⟩
  invFun j := ⟨g.symm j, fun he => j.2 (g.symm_apply_eq.mp he)⟩
  left_inv j := Subtype.ext (g.symm_apply_apply j.val)
  right_inv j := Subtype.ext (g.apply_symm_apply j.val)

def relabel (T : Type) (g : Perm (Fin n)) (r : Fin n) : Rest T r ≃ Rest T (g r) :=
  (move g r).arrowCongr (Equiv.refl T)

def onPorts (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    Perm (Fin n) →* CMatrix (T × Words n T) where
  toFun g := (1 : CMatrix T) ⊗ₖ wires T n g
  map_one' := by rw [map_one, one_kronecker_one]
  map_mul' g h := by rw [map_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem onPorts_unitary (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    UnitaryRep (onPorts T n) := by
  intro g
  change ((1 : CMatrix T) ⊗ₖ wires T n g)ᴴ = (1 : CMatrix T) ⊗ₖ wires T n g⁻¹
  rw [conjTranspose_kronecker, conjTranspose_one, wires_unitary T n g]

theorem onPorts_mul {F : Type} (g : Perm (Fin n)) (D : Matrix (T × Words n T) F ℂ)
    (p : T × Words n T) (w : F) :
    (onPorts T n g * D) p w = D (p.1,p.2 ∘ g) w := by
  rcases p with ⟨a,x⟩
  change ((1 : CMatrix T) ⊗ₖ wires T n g * D) (a,x) w = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact wires_mul g (fun y => D (a,y) w) x

theorem onPorts_J (g : Perm (Fin n)) (r : Fin n) (p : T × Words n T) (w : Rest T r) :
    (onPorts T n g * J T r) p w = J T (g r) p (relabel T g r w) := by
  rw [onPorts_mul, J_entry, J_entry]
  have he : restrict T (g r) p.2 = relabel T g r w ↔ restrict T r (p.2 ∘ g) = w :=
    (relabel T g r).symm_apply_eq.symm
  simp only [he, Function.comp_apply]

theorem onPorts_projector (g : Perm (Fin n)) (r : Fin n) :
    (onPorts T n g * J T r) * (onPorts T n g * J T r)ᴴ =
      J T (g r) * (J T (g r))ᴴ := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv (relabel T g r)
  intro w
  rw [conjTranspose_apply, conjTranspose_apply, onPorts_J, onPorts_J]

theorem Γ_perm (g : Perm (Fin n)) : Commute (Γ T n) (onPorts T n g) := by
  have he : onPorts T n g * Γ T n * onPorts T n g⁻¹ = Γ T n := by
    rw [Γ, Matrix.mul_sum, Matrix.sum_mul]
    apply Fintype.sum_equiv g
    intro r
    rw [← onPorts_unitary T n g, ← onPorts_projector g r, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have ht := congrArg (fun A => A * onPorts T n g) he
  rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at ht
  exact ht.symm

theorem swap_J (r s : Fin n) (p : T × Words n T) (w : Rest T s) :
    (S (onPorts T n) r s * J T s) p w = J T r p ((exchange T r s).symm w) := by
  rw [S, onPorts_mul, J_entry, J_entry]
  have he : restrict T r p.2 = (exchange T r s).symm w ↔
      restrict T s (p.2 ∘ swap r s) = w := (exchange T r s).eq_symm_apply
  simp only [he, Function.comp_apply, swap_apply_right]

theorem other_port {r s : Fin n} (hrs : r ≠ s) :
    J T r * ((J T r)ᴴ * J T s) =
      (Fintype.card T : ℂ)⁻¹ • (S (onPorts T n) r s * J T s) := by
  ext p w
  rw [Matrix.mul_apply, Matrix.smul_apply, swap_J]
  simp_rw [J_offdiag hrs, (exchange T r s).eq_symm_apply.symm]
  simp [mul_ite, mul_comm]

theorem Γ_insert [Nonempty T] (s : Fin n) :
    Γ T n * J T s =
      (1 + (Fintype.card T : ℂ)⁻¹ •
        (∑ r ∈ Finset.univ.erase s, S (onPorts T n) s r)) * J T s := by
  rw [Γ, Matrix.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    Matrix.mul_assoc, J_isometry, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Matrix.mul_assoc, other_port (Finset.mem_erase.mp hr).1, S_comm _ r s]

theorem Γ_last [Nonempty T] :
    Γ T (n+1) * J T (Fin.last n) =
      (1 + (Fintype.card T : ℂ)⁻¹ • X (onPorts T (n+1)) (Fin.last n)) * J T (Fin.last n) := by
  have he : Finset.univ.erase (Fin.last n) = Finset.Iio (Fin.last n) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => lt_of_le_of_ne (Fin.le_last i) h, fun h => h.ne⟩
  rw [Γ_insert, he, X]

end QuantumSwitch.Young.Bell
