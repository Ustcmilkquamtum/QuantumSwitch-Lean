import Accuracy.Allocation.Test.Trial

/-! # Exact phase extraction from the two tagged arms (alloc-compare) -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def leftArm (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I)
    (j : H.J) (w : H.P I j) (K : CMatrix T) :=
  outF C * (Q j w K * ket ((0:Fin 2),C.D d i))

def rightArm (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (j : H.J) (w : H.P I j) (K : CMatrix T) :=
  outE C d * (Q j w K * ket ((1:Fin 2),C.s))

def trialVec (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I) (U : CMatrix I)
    (z : ℂ) (j : H.J) (w : H.P I j) :=
  let K := rotate C d U + z • put C d i
  z • leftArm C Q d i j w K - U * rightArm C Q d j w K

def diffVec (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I) (U : CMatrix I)
    (j : H.J) (w : H.P I j) :=
  leftArm C Q d i j w (rotate C d U) - U * rightArm C Q d j w (put C d i)

theorem trial_bound (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i : I) (U : Matrix.unitaryGroup I ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j, ∑ w, mass (trialVec C Q d i U.val z j w) ≤ 16 * N * ε := by
  have hb : ‖z • outF C‖ ≤ 1 := by simpa only [norm_smul,hz,one_mul] using outF_norm C
  have hd : ‖U.val * outE C d‖ ≤ 1 :=
    (TwoSided.left_contraction (TwoSided.opNorm_le_one_of_isometry (Cut.unitary_left U)) _).trans
      (outE_norm C d)
  have hu := compare hs hQ hpos hA (s := C.s) (mass_ket ((0:Fin 2),C.D d i))
    (mass_ket ((1:Fin 2),C.s)) hb hd (trial_norm C d U i hz) (trial_ideal C p Z d i U.val z)
  simp only [Matrix.smul_mul,Matrix.mul_assoc] at hu
  exact hu

omit [DecidableEq I] in
theorem extract (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I) (U : CMatrix I)
    (j : H.J) (w : H.P I j) :
    diffVec C Q d i U j w =
      (2:ℂ)⁻¹ • (trialVec C Q d i U 1 j w - trialVec C Q d i U (-1) j w) := by
  simp only [trialVec,diffVec,leftArm,rightArm,one_smul,neg_smul,map_add,map_neg,
    Matrix.add_mul,Matrix.neg_mul,Matrix.mul_add,Matrix.mul_neg]
  module

theorem pair_cost {X : Type} [Fintype X] (P R : Ket X) :
    mass ((2:ℂ)⁻¹ • (P - R)) ≤ (mass P + mass R) / 2 := by
  rw [half_mass,ket_sum,ket_sum,ket_sum,← sum_add_distrib,sum_div,sum_div]
  exact sum_le_sum fun i _ => by rw [Matrix.sub_apply]; linarith [sq_diff (P i ()) (R i ())]

theorem diff_bound (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i : I) (U : Matrix.unitaryGroup I ℂ) :
    ∑ j, ∑ w, mass (diffVec C Q d i U.val j w) ≤ 16 * N * ε := by
  have hh := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun w _ =>
    pair_cost (trialVec C Q d i U.val 1 j w) (trialVec C Q d i U.val (-1) j w)
  simp only [← extract,← sum_div,sum_add_distrib] at hh
  linarith [trial_bound hs hQ hpos C hA d i U (z := 1) norm_one,
    trial_bound hs hQ hpos C hA d i U (z := -1) (by simp)]

end QuantumSwitch.Accuracy.Allocation.Test
