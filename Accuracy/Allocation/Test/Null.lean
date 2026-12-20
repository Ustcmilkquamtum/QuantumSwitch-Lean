import Accuracy.Allocation.Test.Completion
import Accuracy.Allocation.Physical.Query

/-! # Projection tests with exactly zero ideal amplitude -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}


variable {R Y U J : Type} [Fintype R] [DecidableEq R] [Fintype Y] [Fintype U] [Fintype J]

def completedOps (s : T) (K : CMatrix T) : Unit ⊕ T → CMatrix T :=
  Sum.elim (fun _ => K) (resetOp s (CFC.sqrt (1 - Kᴴ * K)))

theorem complete_map (s : T) {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    (complete s K hk).map = MatrixMap.ofKraus (completedOps (T := T) s K) := by
  let R := CFC.sqrt (1 - Kᴴ * K)
  have he : MatrixMap.ofKraus (resetOp s R) = Cut.outcome s (1 - Kᴴ * K) := by
    rw [reset_map,show Rᴴ = R from sqrt_adjoint _,CFC.sqrt_mul_sqrt_self _ (gram_sub hk)]
  change Circuit.ad K + Cut.outcome s (1 - Kᴴ * K) = _
  rw [← he]
  apply LinearMap.ext
  intro ρ
  simp [Circuit.ad,completedOps,MatrixMap.ofKraus,Fintype.sum_sum_type,R]

theorem certain_map (s : T) :
    (Cut.certain s).map = MatrixMap.ofKraus (fun j : T => Matrix.single s j 1) := by
  have h := reset_map s 1
  rw [show resetOp s 1 = fun j => Matrix.single s j (1:ℂ) by
    funext j; simp [resetOp],conjTranspose_one,Matrix.one_mul] at h
  exact h.symm

theorem zero_value {D : Channel T T} {F : J → CMatrix T} {K : U → CMatrix T}
    (ha : A.map = MatrixMap.ofKraus F) (hd : D.map = MatrixMap.ofKraus K)
    (P : Matrix T.controlled R ℂ) (B : Matrix Y (R × T.controlled) ℂ)
    (hz : ∀ j u, B * col (switchOp (F j) (K u) * P) = 0) :
    value P B (qSwitch A D).map = 0 := by
  rw [qSwitch_map_eq_ofKraus _ _ ha hd,value_kraus]
  simp [hz,mass]

def Null (F : J → CMatrix T) (s : T) (P : Matrix T.controlled R ℂ)
    (B : Matrix Y (R × T.controlled) ℂ) (K : CMatrix T) : Prop :=
  ∀ j, B * col (switchOp (F j) K * P) = 0 ∧ B * col (switchOp (F j) 1 * P) = 0 ∧
    ∀ V : CMatrix T, (∀ x y, x ≠ s → V x y = 0) → B * col (switchOp (F j) V * P) = 0

omit [DecidableEq I] in
theorem empty_test (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) {F : J → CMatrix T}
    (ha : A.map = MatrixMap.ofKraus F) {s : T} (P : Matrix T.controlled R ℂ)
    (hp : mass P = 1) (B : Matrix Y (R × T.controlled) ℂ) (hb : ‖B‖ ≤ 1)
    (K : CMatrix T) (hk : ‖K‖ ≤ 1) (hz : Null (T := T) F s P B K) :
    ∑ j, ∑ w, mass (B * col (Q j w K * P)) ≤ 4 * N * ε := by
  have hi : (Channel.idChannel T).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix T)) := by
    apply LinearMap.ext
    intro ρ
    simp [MatrixMap.ofKraus,Channel.idChannel]
  have h₀ := zero_value ha hi P B (fun j _ => (hz j).2.1)
  have h₁ := zero_value ha (complete_map (T := T) s hk) P B (by
    rintro j (u|t)
    · exact (hz j).1
    · apply (hz j).2.2
      intro x y hx
      simp [completedOps,resetOp,Matrix.mul_apply,hx.symm])
  have h₂ := selection hs hQ hpos (complete s K hk) (fun _ : Unit => K)
    (remainder s hk) P hp B hb
  rw [mix_value,h₀,h₁] at h₂
  simpa using h₂

end QuantumSwitch.Accuracy.Allocation.Test
