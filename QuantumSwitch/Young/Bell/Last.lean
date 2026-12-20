import QuantumSwitch.Young.Branch
import QuantumSwitch.Young.Bell.Output

/-! # Bell insertion at the last position and the adjacent-sector identity -/

open QIT Matrix Equiv
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def remaining : Rest T (Fin.last n) ≃ Words n T :=
  (finSuccAboveEquiv (Fin.last n)).symm.arrowCongr (Equiv.refl T)

def lastPort : Matrix (T × Words (n+1) T) (Words n T) ℂ :=
  (J T (Fin.last n)).submatrix id (remaining T n).symm

variable {T n}

omit [Fintype T] [DecidableEq T] in
theorem remaining_restrict (w : Words (n+1) T) :
    remaining T n (restrict T (Fin.last n) w) = trim w := by
  funext i
  change w ((finSuccAboveEquiv (Fin.last n) i).val) = w i.castSucc
  rw [finSuccAboveEquiv_apply]
  simp

theorem lastPort_apply (p : T × Words (n+1) T) (w : Words n T) :
    lastPort T n p w = if p.1 = p.2 (Fin.last n) ∧ trim p.2 = w
      then ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) else 0 := by
  rw [lastPort, submatrix_apply, J_entry]
  simp only [id_eq, (remaining T n).eq_symm_apply, remaining_restrict]

theorem lastPort_map (g : Perm (Fin n)) :
    onPorts T (n+1) (fixLast n g) * lastPort T n = lastPort T n * wires T n g := by
  ext p w
  rw [onPorts_mul, lastPort_apply, Matrix.mul_apply]
  have he : trim (p.2 ∘ fixLast n g) = trim p.2 ∘ g := by
    funext i
    simp [trim]
  have he' : trim p.2 ∘ g = w ↔ trim p.2 = w ∘ g.symm := by
    constructor
    · rintro rfl; ext; simp
    · intro h; rw [h]; ext; simp
  simp only [he, he', Function.comp_apply, fixLast_top, wires_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, lastPort_apply]

theorem lastPort_gram [Nonempty T] :
    (lastPort T n)ᴴ * lastPort T n = 1 := by
  ext x y
  have he := congrArg (fun A => A ((remaining T n).symm x) ((remaining T n).symm y))
    (J_isometry (T := T) (Fin.last n))
  simp only [Matrix.one_apply, (remaining T n).symm.apply_eq_iff_eq] at he
  rw [Matrix.one_apply]
  exact he

theorem lastPort_action [Nonempty T] :
    Γ T (n+1) * lastPort T n =
      (1 + (Fintype.card T : ℂ)⁻¹ • X (onPorts T (n+1)) (Fin.last n)) * lastPort T n := by
  ext p w
  exact congrArg (fun A : Matrix (T × Words (n+1) T) (Rest T (Fin.last n)) ℂ =>
    A p ((remaining T n).symm w)) (Γ_last (T := T))

theorem amplify_schur (μ : YoungDiagram) :
    (1 : CMatrix T) ⊗ₖ schur T n μ = sector (onPorts_unitary T n) μ :=
  (amplify_cut (wires_unitary T n) (onPorts_unitary T n) (fun _ => rfl) _).symm

theorem lastPort_zero {μ ν : YoungDiagram} (h : ¬Branch μ ν) :
    ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) * lastPort T n * schur T n μ = 0 := by
  rw [amplify_schur]
  exact map_orthogonal (onPorts_unitary T (n+1)) μ ν (wires_unitary T n) _
    lastPort_map h

theorem lastPort_eigen [Nonempty T] (μ ν : YoungDiagram) :
    Γ T (n+1) * (((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) * lastPort T n * schur T n μ) =
      (1 + ((total ν - total μ : ℤ) : ℂ) / (Fintype.card T : ℂ)) •
        (((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) * lastPort T n * schur T n μ) := by
  let h := onPorts_unitary T (n+1)
  let P := sector h ν
  let K := X (onPorts T (n+1)) (Fin.last n)
  have hc : P * Γ T (n+1) = Γ T (n+1) * P := cut_commutes _ _ _ Γ_perm
  have hx : P * K = K * P :=
    (lift_X P (ρ := onPorts T (n+1)) (σ := onPorts T (n+1))
      (fun i j => (sector_perm h ν (swap i j)).symm.eq) (Fin.last n)).symm
  have hX := map_X h μ ν (wires_unitary T n) (lastPort T n) lastPort_map
  rw [amplify_schur]
  change Γ T (n+1) * (P * lastPort T n * schur T n μ) =
    _ • (P * lastPort T n * schur T n μ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc P,
    lastPort_action, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, ← Matrix.mul_assoc P, hx, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_assoc K, Matrix.mul_assoc K]
  change _ + (Fintype.card T : ℂ)⁻¹ • (K * (P * lastPort T n * schur T n μ)) = _
  change K * (P * lastPort T n * schur T n μ) = _ at hX
  rw [hX, smul_smul, add_smul, one_smul, div_eq_mul_inv, mul_comm]
  rfl

end QuantumSwitch.Young.Bell
