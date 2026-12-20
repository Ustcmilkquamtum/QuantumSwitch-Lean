import Accuracy.Allocation.Test.Bell
import Accuracy.Allocation.Test.Completion
import Accuracy.Allocation.Physical.Query

/-! # The data coefficient for both the original and tilted experiments -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}


theorem identity_family (T : Type) [Fintype T] [DecidableEq T] :
    (Channel.idChannel T).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix T)) := by
  apply LinearMap.ext
  intro ρ
  simp [MatrixMap.ofKraus,Channel.idChannel]

theorem single_mass {X : Type} [Fintype X] [DecidableEq X] (x y : X) (O : CMatrix X) :
    mass (Matrix.single () ((),y) (1:ℂ) * col (O * Matrix.single x () (1:ℂ))) = ‖O y x‖^2 := by
  simp [mass_abs,Matrix.mul_apply,col,Matrix.single_apply,ite_mul,mul_ite]

omit [DecidableEq I] in
theorem selected_data (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (he : (N:ℝ)*ε ≤ 1) {J : Type} [Fintype J]
    (K : J → CMatrix T) (hk : A.map = MatrixMap.ofKraus K)
    (s x : T) (hzero : ∀ j, K j x s = 0) :
    ∑ j, ∑ w, ‖Q j w (Matrix.single x s 1) (0,x) (0,s)‖^2 ≤ 8 := by
  let P : Matrix T.controlled Unit ℂ := Matrix.single (0,s) () 1
  let B : Matrix Unit (Unit × T.controlled) ℂ := Matrix.single () ((),(0,x)) 1
  let J₀ := (Channel.idChannel T)
  let D := complete s (Matrix.single x s 1) (single_norm s x)
  have hP : mass P = 1 := ket_mass _
  have hB : ‖B‖ ≤ 1 := single_norm _ _
  have h₀ : value P B (qSwitch A J₀).map = 0 := by
    rw [qSwitch_map_eq_ofKraus _ _ hk (identity_family T),value_kraus]
    simp [P,B,single_mass,hzero]
  have h₁ := selection hs hQ hpos D (fun _ : Unit => Matrix.single x s 1)
    (remainder s (single_norm s x)) P hP B hB
  rw [mix_value, h₀,zero_add,sub_zero] at h₁
  simp only [P,B,single_mass,Fintype.sum_unique] at h₁
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  refine h₁.trans ?_
  rw [mul_add,← mul_assoc,mul_one_div,show 4 * (N:ℝ) / N = 4 by field_simp]
  have hv := value_le_one (qSwitch A D) P hP B hB
  dsimp only [P,B] at hv
  linarith

variable [Nonempty I] {p : ℝ} {Z : CMatrix (Pair I)}

theorem data_estimate (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (he : (N:ℝ)*ε ≤ 1)
    (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) :
    ∑ j, mass (a C Q d j) ≤ 8 := by
  refine data_bound C d 8 fun i => selected_data hs hQ hpos he _ hA _ _ ?_
  rintro (_|x)
  · rw [Physical.kraus,idle_off C p (not_onData_s C)]
    simp [Layout.D,Layout.s]
  · exact emit_off C p _ x (not_onData_s C) _

theorem tilted_data (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (he : (N:ℝ)*ε ≤ 1)
    (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (tilted C p Z)) (d : Color) :
    ∑ j, mass (a C Q d j) ≤ 8 := by
  refine data_bound C d 8 fun i => selected_data hs hQ hpos he _ hA _ _ ?_
  rintro (_|(_|x))
  · simp [tilted,extra,Layout.D,Layout.s]
  · rw [tilted,Matrix.smul_apply,idle_off C p (not_onData_s C)]
    simp [Layout.D,Layout.s]
  · simp [tilted,erased,emit_off C p (L Z) x (not_onData_s C)]

end QuantumSwitch.Accuracy.Allocation.Test
