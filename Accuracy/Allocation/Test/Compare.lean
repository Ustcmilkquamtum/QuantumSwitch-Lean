import Accuracy.Allocation.Test.Tag

/-! # A uniform two-arm test for subnormalized physical histories -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J]

def Admissible {X : Type} [DecidableEq X] (s : X) (K V : CMatrix X) :=
  V = K ∨ V = 1 ∨ ∀ x y, x ≠ s → V x y = 0

omit [DecidableEq I] in
theorem compare (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) {F : J → CMatrix T}
    (ha : A.map = MatrixMap.ofKraus F) {s : T} {P R : Ket T.controlled}
    (hp : mass P = 1) (hr : mass R = 1) {B D : Matrix Y T.controlled ℂ}
    (hb : ‖B‖ ≤ 1) (hd : ‖D‖ ≤ 1) {K : CMatrix T} (hk : ‖K‖ ≤ 1)
    (hz : ∀ j V, Admissible s K V →
      B * (switchOp (F j) V * P) = D * (switchOp (F j) V * R)) :
    ∑ j, ∑ w, mass (B * (Q j w K * P) - D * (Q j w K * R)) ≤ 16 * N * ε := by
  have he (j : J) (V : CMatrix T) (hv : Admissible s K V) :
      readTag B D * col (switchOp (F j) V * tag P R) = 0 := by
    rw [tag_apply,hz j V hv,sub_self,smul_zero]
  have hn : Null (T := T) F s (tag P R) (readTag B D) K :=
    fun j => ⟨he j K (.inl rfl),he j 1 (.inr (.inl rfl)),fun V h => he j V (.inr (.inr h))⟩
  have hh := empty_test hs hQ hpos ha _ (tag_mass hp hr) _ (tag_norm hb hd) K hk hn
  simp only [tag_apply,half_mass,← sum_div] at hh
  linarith

omit [DecidableEq I] in
theorem forbidden (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) {F : J → CMatrix T}
    (ha : A.map = MatrixMap.ofKraus F) {s : T} {P : Ket T.controlled}
    (hp : mass P = 1) {B : Matrix Y T.controlled ℂ} (hb : ‖B‖ ≤ 1)
    {K : CMatrix T} (hk : ‖K‖ ≤ 1)
    (hz : ∀ j V, Admissible s K V → B * (switchOp (F j) V * P) = 0) :
    ∑ j, ∑ w, mass (B * (Q j w K * P)) ≤ 16 * N * ε := by
  have hh := compare hs hQ hpos ha (s := s) hp hp hb
    (show ‖(0 : Matrix Y T.controlled ℂ)‖ ≤ 1 by simp) hk
    (fun j V hv => (hz j V hv).trans (Matrix.zero_mul _).symm)
  simpa only [Matrix.zero_mul,sub_zero] using hh

end QuantumSwitch.Accuracy.Allocation.Test
