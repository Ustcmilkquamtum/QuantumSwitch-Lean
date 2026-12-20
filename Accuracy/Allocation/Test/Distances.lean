import Accuracy.Allocation.Test.Polarize
import Accuracy.Allocation.Projection
import Accuracy.Allocation.Physical.ObservedMass

/-! # Squared distances and masses before discarding the marked memory -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

omit [DecidableEq I] in
theorem flag_mass (C : Layout I T) (d : Color) (Q : SlotsMap I T H) (j : H.J) :
    mass (flagVec C Q d j) = mass (g C Q d j) := by
  rw [mass_abs,mass_abs]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [flagVec,Matrix.of_apply,Fintype.sum_unique]

theorem diff_entry (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i l : I)
    (j : H.J) (w : H.P I j) :
    (directVec C Q d j - flagVec C Q d j) (i,l) w =
      bellScale I * diffVec C Q d i 1 j w l () := by
  simp only [Matrix.sub_apply,directVec,Matrix.of_apply,wave,direct,flagVec,g,flag,inserted,
    raw,diffVec,Matrix.one_mul,leftArm,rightArm,outF,outE,read_eval,ket_eval,put,mul_sub]

theorem direct_distance [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) :
    ∑ j, mass (directVec C Q d j - flagVec C Q d j) ≤ 16 * N * ε := by
  have hm (j : H.J) : mass (directVec C Q d j - flagVec C Q d j) =
      ∑ i, ‖bellScale I‖^2 * ∑ w, mass (diffVec C Q d i 1 j w) := by
    rw [mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [swap_sum]
    simp only [ket_sum,mul_sum,diff_entry,norm_mul,mul_pow]
  simp only [hm]
  exact avg_bound (H := H) (fun i => diff_bound hs hQ hpos C hA d i 1)

omit [DecidableEq I] in
theorem flag_bound_total [Nonempty I] (hQ : Subrealizes c A Q) (C : Layout I T) (d : Color) :
    ∑ j, mass (g C Q d j) ≤ N :=
  (sum_le_sum fun _ _ => mass_flag _ _ _).trans (Physical.inserted_bound hQ C 1 d)

theorem flag_partial [Nonempty I] (C : Layout I T) (Q : SlotsMap I T H) (j : H.J) :
    partialTraceB (shared (g C Q 1 j) * (shared (g C Q 0 j))ᴴ) =
      flagVec C Q 1 j * (flagVec C Q 0 j)ᴴ := by
  rw [shared_cross]
  ext
  simp [partialTraceB,Matrix.mul_apply,flagVec]

end QuantumSwitch.Accuracy.Allocation.Test
