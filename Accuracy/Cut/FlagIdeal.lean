import Accuracy.Cut.Flags
import Accuracy.Cut.Probe

/-! # The ideal flag experiment, on either input control -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T : Register} {I : Type} [Fintype I] [DecidableEq I]

def target (E : CMatrix T) : CMatrix T.controlled := (1 : CMatrix (Fin 2)) ⊗ₖ E

theorem target_good {E : CMatrix T} (h : Good E) : Good (target (T := T) E) := good_one.tensor h

theorem target_sub (E : CMatrix T) :
    target (T := T) (1-E) = 1 - target (T := T) E := by
  rw [target,target,kron_sub, Matrix.one_kronecker_one]

theorem target_inject (E : CMatrix T) (s : Fin 2) :
    target (T := T) E * inject T s = inject T s * E := by
  ext ⟨i,x⟩ y
  by_cases hi : i = s <;> simp [target,inject,Matrix.mul_apply,Matrix.one_apply,
    mul_ite,ite_mul,hi]

theorem target_trace (E N : CMatrix T) (s : Fin 2) :
    (target (T := T) E * (inject T s * N * (inject T s)ᴴ)).trace = (E*N).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, target_inject, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, inject_iso,Matrix.one_mul]

set_option maxHeartbeats 300000 in
theorem ideal_inject (A B : Channel T T) (N : CMatrix T) (s : Fin 2) :
    (qSwitch A B).map (inject T s * N * (inject T s)ᴴ) =
      inject T s * (if s = 0 then B.map (A.map N) else A.map (B.map N)) * (inject T s)ᴴ := by
  obtain ⟨F,hF⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  obtain ⟨G,hG⟩ := MatrixMap.exists_kraus_of_choi_psd B.map B.completelyPositive
  have hh (U : CMatrix T.controlled) (C : CMatrix T)
      (h : U * inject T s = inject T s * C) :
      U * (inject T s * N * (inject T s)ᴴ) * Uᴴ =
      inject T s * (C * N * Cᴴ) * (inject T s)ᴴ := by
    have ht := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at ht
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc _ (inject T s)ᴴ,ht]
    simp only [Matrix.mul_assoc]
  rw [qSwitch_map_eq_ofKraus A B hF hG,hF,hG]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_prod_type]
  simp only [fun a b => hh _ _ (switch_inject a b s)]
  by_cases hs : s = 0
  · simp only [orderedOp,hs,ite_true,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]
    exact Finset.sum_comm
  · simp only [orderedOp,ite_eq_right hs,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem ideal_target (A B : Channel T T) (P : Matrix T I ℂ) (s : Fin 2) (E : CMatrix T) :
    probe (target (T := T) E) (qSwitch A B).map (inject T s * P) =
      probe E (if s = 0 then B.map.comp A.map else A.map.comp B.map) P := by
  ext i j
  have he (R : CMatrix I) : inject T s * P * R * (inject T s * P)ᴴ =
      inject T s * (P * R * Pᴴ) * (inject T s)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [probe_entry,probe_entry,he,ideal_inject,target_trace]
  split <;> rfl

theorem flag_fixed {V : ReferenceIsometry I T} {u : T} (hu : Outside V u)
    (e : T) (K L : CMatrix I) (h : Kᴴ * K + Lᴴ * L = 1) :
    (channel V e K L h).map (flag u) = flag u := by
  have hp : Code.perp V * flag u = flag u := perp_outside V u hu
  have hp' := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul,Code.perp_adjoint,
    show (flag u)ᴴ = flag u by simp [flag,Matrix.conjTranspose_single]] at hp'
  have hz : V.matrixᴴ * flag u = 0 := outside_mul V u hu
  rw [channel_run, Trial.run, LinearMap.add_apply,LinearMap.add_apply,Circuit.ad_apply,
    Circuit.ad_apply]
  simp [trial,Trial.erased, MatrixMap.ofKraus,Matrix.mul_assoc _ V.matrixᴴ (flag u),
    hz,hp,hp']

theorem flag_orders {A : Channel T T} {u : T} (h : A.map (flag u) = flag u)
    (E : CMatrix T) : A.map.comp (outcome u E) = outcome u E := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply,outcome_apply,map_smul,h]

end QuantumSwitch.Accuracy.Cut
