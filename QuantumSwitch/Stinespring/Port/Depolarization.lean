import QuantumSwitch.Stinespring.Port.Noise
import QuantumSwitch.Stinespring.Port.Error

/-!
# Exact depolarizing decomposition of the teleportation channel

The isotropic two-dimensional form, trace normalization, and the Bell
overlap determine the two coefficients. Thus fidelity loss controls the
operational error linearly, for every reference and every intervention.
-/

namespace QuantumSwitch.Port

open QIT Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {F : ℝ}

def choiState (P : Channel T T) : State (T × T) :=
  ((Channel.idChannel T).prod P).applyState (State.maximallyEntangled (Equiv.refl T))

theorem choiState_matrix (P : Channel T T) :
    (choiState P).matrix = (Fintype.card T : ℂ)⁻¹ • MatrixMap.choi P.map :=
  normalized_choi P

theorem fidelity_bounds (P : Channel T T) (hf : fidelity P = (F : ℂ)) : 0 ≤ F ∧ F ≤ 1 := by
  let ρ := choiState P
  change (bell T * ρ.matrix).trace = (F : ℂ) at hf
  have h₀ := (ρ.pos.mul_mul_conjTranspose_same (bell T)).trace_nonneg
  rw [bell_adjoint, Matrix.trace_mul_cycle, bell_square, hf] at h₀
  have h₁ := (ρ.pos.mul_mul_conjTranspose_same (1 - bell T)).trace_nonneg
  rw [complement_adjoint, Matrix.trace_mul_cycle, complement_square, Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub, ρ.trace_eq_one, hf] at h₁
  exact ⟨by exact_mod_cast h₀, by exact_mod_cast (sub_nonneg.mp h₁)⟩

theorem state_decomposition (hd : 2 ≤ Fintype.card T) (ρ : State (T × T)) (a b : ℂ)
    (h : ρ.matrix = a • (1 : CMatrix (T × T)) + b • bell T)
    (hf : (bell T * ρ.matrix).trace = (F : ℂ)) :
    ρ.matrix = (F : ℂ) • bell T + ((1 : ℂ) - F) • noiseState T := by
  rw [h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, bell_square,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, bell_trace] at hf
  simp only [smul_eq_mul, mul_one] at hf
  have ht := ρ.trace_eq_one
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, bell_trace,
    Fintype.card_prod, Nat.cast_mul, smul_eq_mul, smul_eq_mul, mul_one] at ht
  have ha : (1 - (F : ℂ)) * ((Fintype.card T : ℂ)^2 - 1)⁻¹ = a := by
    rw [← div_eq_mul_inv, div_eq_iff (denom_ne hd), ← hf]
    linear_combination -ht
  rw [h, noiseState, smul_smul, ha, ← hf]
  module

theorem isotropic_decomposition (hd : 2 ≤ Fintype.card T) (P : Channel T T) (a b : ℂ)
    (h : MatrixMap.choi P.map = a • (1 : CMatrix (T × T)) + b • identityChoi T)
    (hf : fidelity P = (F : ℂ)) :
    (choiState P).matrix = (F : ℂ) • bell T + ((1 : ℂ) - F) • noiseState T := by
  refine state_decomposition hd (choiState P)
    ((Fintype.card T : ℂ)⁻¹ * a) ((Fintype.card T : ℂ)⁻¹ * (b * Fintype.card T)) ?_ hf
  rw [choiState_matrix, h, identityChoi_eq, smul_add, smul_smul, smul_smul, smul_smul]
  simp only [mul_assoc]

theorem as_mixture (hd : 2 ≤ Fintype.card T) (P : Channel T T)
    (h : (choiState P).matrix = (F : ℂ) • bell T + ((1 : ℂ) - F) • noiseState T) :
    Mixture F P (Channel.idChannel T) (noise hd) := by
  let Q : MatrixMap T T :=
    (F : ℂ) • (Channel.idChannel T).map + ((1-F : ℝ) : ℂ) • (noise hd).map
  have eq : MatrixMap.choi Q =
      (F : ℂ) • MatrixMap.choi (Channel.idChannel T).map +
        ((1-F : ℝ) : ℂ) • MatrixMap.choi (noise hd).map := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rfl
  have he : P.map = Q := by
    apply MatrixMap.choi_inj
    rw [eq, id_choi, identityChoi_eq, noise_choi]
    rw [choiState_matrix] at h
    have h' := congrArg ((Fintype.card T : ℂ) • ·) h
    rw [smul_inv_smul₀ (by exact_mod_cast Fintype.card_ne_zero)] at h'
    rw [h']
    push_cast
    module
  exact fun X => DFunLike.congr_fun he X

theorem accurate_central {n : ℕ} {ε : ℝ} (hd : 2 ≤ Fintype.card T) (hn : 0 < n)
    (c : YoungDiagram → ℝ) (hc : ((central T n c)ᴴ * central T n c).trace = 1)
    (hf : fidelity (Program.decode (retrieve (measurement T n hn) T) (resource _ hc).state) =
      (F : ℂ)) (he : 1 - F ≤ ε) :
    Accurate (measurement T n hn) (resource _ hc).state ε := by
  obtain ⟨a,b,h⟩ := choi_isotropic c hn hc
  obtain ⟨h₀,h₁⟩ := fidelity_bounds _ hf
  exact ⟨F,noise hd,h₀,h₁,he,as_mixture hd _ (isotropic_decomposition hd _ _ _ h hf)⟩

end

end QuantumSwitch.Port
