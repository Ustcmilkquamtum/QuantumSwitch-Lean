import Accuracy.Allocation.Test.Ray

/-! # Wrong-control tests and agreement of the two surviving amplitudes -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def amp (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) (d : Color) (i : I)
    (j : H.J) (w : H.P I j) (y : Fin 2 × T) : ℂ := Q j w (put C d i) y (b,C.s)

def lost (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) (d : Color) (i : I)
    (j : H.J) (w : H.P I j) (y : Fin 2 × T) : ℂ :=
  if goodRay C b d i y then 0 else amp C Q b d i j w y

theorem lost_bound (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (b : Fin 2) (d : Color) (i : I) :
    ∑ j, ∑ w, ∑ y, ‖lost C Q b d i j w y‖^2 ≤ 16 * N * ε := by
  have hu := forbidden hs hQ hpos hA (s := C.s) (mass_ket (b,C.s))
    (mask_norm (fun y => ¬ goodRay C b d i y)) (show ‖put C d i‖ ≤ 1 from single_norm _ _)
    (fun x _ hv => ray_ideal C p Z x hv b)
  simp only [ket_sum,mask_eval,ket_eval,ite_not] at hu
  exact hu

def tap (y : T.controlled) := read (fun _ : Unit => y)

theorem tap_norm (y : T.controlled) : ‖tap (T := T) y‖ ≤ 1 :=
  read_norm (fun _ _ _ => Subsingleton.elim _ _)

theorem tap_eval (y : T.controlled) (P : Ket T.controlled) (u v : Unit) :
    (tap (T := T) y * P) u v = P y () := by cases v; exact read_eval _ _ _ _

theorem agreement (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i : I)
    (y : T) (z : ℂ) (hzn : ‖z‖ ≤ 1)
    (hz : ∀ x, ∀ V : CMatrix T, Admissible C.s (put C d i) V →
      z * (V * Physical.kraus C p Z x) y C.s = (Physical.kraus C p Z x * V) y C.s) :
    ∑ j, ∑ w, ‖z * amp C Q 0 d i j w (0,y) - amp C Q 1 d i j w (1,y)‖^2 ≤
      16 * N * ε := by
  have hB : ‖z • tap (T := T) (0,y)‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hzn (norm_nonneg _)).trans (by rw [one_mul]; exact tap_norm _)
  have hu := compare hs hQ hpos hA (s := C.s) (mass_ket ((0:Fin 2),C.s))
    (mass_ket ((1:Fin 2),C.s)) hB (tap_norm (T := T) (1,y))
    (show ‖put C d i‖ ≤ 1 from single_norm _ _) (by
      intro x V hv
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,tap,read_eval,ket_eval,switchOp_apply,
        ite_true,one_ne_zero,ite_false]
      exact hz x V hv)
  simp only [ket_sum,Fintype.sum_unique,Matrix.sub_apply,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,tap,read_eval,ket_eval] at hu
  exact hu

theorem rest_agreement (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i : I) :
    ∑ j, ∑ w, ‖amp C Q 0 d i j w (0,C.s) - amp C Q 1 d i j w (1,C.s)‖^2 ≤
      16 * N * ε := by
  simpa only [one_mul] using agreement hs hQ hpos C hA d i C.s 1 (le_of_eq norm_one)
    (fun x V hv => by rw [one_mul,right_s,ray_left C p Z x hv,at_idle]; simp [mul_comm])

theorem data_agreement (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hp : 0 ≤ p) (d : Color) (i : I) :
    ∑ j, ∑ w, ‖decay p * amp C Q 0 d i j w (0,C.D d i) -
      amp C Q 1 d i j w (1,C.D d i)‖^2 ≤ 16 * N * ε := by
  refine agreement hs hQ hpos C hA d i (C.D d i) _ (decay_norm hp) fun x V hv => ?_
  rw [right_s,ray_left C p Z x hv,at_data]
  have hn : C.D d i ≠ C.s := by simp [Layout.D,Layout.s]
  simp [hn,mul_left_comm,mul_comm]

end QuantumSwitch.Accuracy.Allocation.Test
