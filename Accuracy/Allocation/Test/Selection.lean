import Accuracy.Allocation.Test.Probe
import Accuracy.Allocation.Test.Subrealizes

/-! # Uniform positive selection, including subfamilies of tilted histories -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}
variable {R Y U : Type} [Fintype R] [DecidableEq R] [Fintype Y] [Fintype U]

theorem expanded (hQ : Realizes c A Q) (K : U → CMatrix T) :
    MatrixMap.ofKraus (slotKraus Q K) = selected c A.map (MatrixMap.ofKraus K) := by
  apply LinearMap.ext
  intro ρ
  rw [← hQ K ρ]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sigma,
    Fintype.sum_prod_type,slotKraus]

theorem subrealizes (hQ : Realizes c A Q) : Subrealizes c A Q := by
  intro U inst K
  rw [expanded hQ,sub_self]
  have he : (0 : MatrixMap T.controlled T.controlled) =
      MatrixMap.ofKraus (fun _ : Empty => 0) := by
    apply LinearMap.ext
    intro ρ
    simp [MatrixMap.ofKraus]
  rw [he]
  exact MatrixMap.ofKraus_completelyPositive _

theorem lower_value {F G : MatrixMap T.controlled T.controlled}
    (P : Matrix T.controlled R ℂ) (B : Matrix Y (R × T.controlled) ℂ)
    (h : MatrixMap.IsCompletelyPositive (G - F)) :
    value P B F ≤ value P B G := by
  have he : MatrixMap.IsCompletelyPositive (((1:ℝ):ℂ) • G - F) := by simpa using h
  simpa only [one_mul] using dominated P B he

theorem selection (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (D : Channel T T) (K : U → CMatrix T)
    (hd : MatrixMap.IsCompletelyPositive (D.map - MatrixMap.ofKraus K))
    (P : Matrix T.controlled R ℂ) (hp : mass P = 1)
    (B : Matrix Y (R × T.controlled) ℂ) (hb : ‖B‖ ≤ 1) :
    ∑ j, ∑ w, ∑ l, mass (B * col (Q j w (K l) * P)) ≤
      4 * (N : ℝ) * (value P B (qSwitch A (mixture (T := T) hN D)).map + ε) := by
  have h₁ := lower_value (T := T) P B (hQ K)
  rw [value_kraus] at h₁
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,slotKraus] at h₁
  have h₂ := hpos D _ (MatrixMap.ofKraus_completelyPositive K) hd
  rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h₂
  exact h₁.trans ((dominated P B h₂).trans (mul_le_mul_of_nonneg_left
    (test_close (hs A _) P hp B hb) (by positivity)))

open Paper.Exact

theorem mix_value (A D : Channel T T) (hN : 0 < N)
    (P : Matrix T.controlled R ℂ) (B : Matrix Y (R × T.controlled) ℂ) :
    value P B (qSwitch A (mixture (T := T) hN D)).map =
      value P B (qSwitch A (Channel.idChannel T)).map + 1 / (N:ℝ) *
        (value P B (qSwitch A D).map - value P B (qSwitch A (Channel.idChannel T)).map) := by
  rw [qSwitch_blend_right A (Channel.idChannel T) D _ ((1/(N:ℝ):ℝ) : ℂ) rfl]
  have eq (F G : MatrixMap T.controlled T.controlled) (z : ℂ) :
      Cut.reference (blend F G z) P = Cut.reference F P +
        z • (Cut.reference G P - Cut.reference F P) := by
    ext
    simp only [blend,Cut.reference,Circuit.kron_add_smul_left,MatrixMap.kron_sub_left,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply]
  simp only [value,eq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul,Complex.add_re,
    Complex.re_ofReal_mul,Complex.sub_re]

end QuantumSwitch.Accuracy.Allocation.Test
