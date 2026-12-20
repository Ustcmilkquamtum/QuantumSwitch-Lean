import Accuracy.Allocation.Physical.Tracks

/-!
# Total mass under a subfamily of physical histories

At the selected slot all matrix units with a fixed output form a reset
channel. Restricting their inputs to a flag sector is a positive test.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
  {H : History} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}

def resetK (y : T) (x : T) : CMatrix T := Matrix.single y x 1

theorem reset_tp (y : T) : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (resetK y)) := by
  apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
  ext i j
  simp [MatrixMap.krausAdjoint,resetK,Matrix.sum_apply,Matrix.single_apply,
    Matrix.one_apply,ite_and]

theorem unit_trace {X : Type} [Fintype X] [DecidableEq X] (U : CMatrix X) (x : X) :
    (U * Matrix.single x x 1 * Uᴴ).trace.re = ∑ y, ‖U y x‖^2 := by
  rw [Matrix.trace_mul_cycle,Matrix.trace_mul_single]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]

omit [DecidableEq I] in
theorem tested_mass {U : Type} [Fintype U] (hQ : Subrealizes c A Q)
    (K : U → CMatrix T) (hK : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (b : Color) (x : T) :
    ∑ j, ∑ i, mass (raw Q j (K i) b x) ≤ N := by
  let ρ : CMatrix T.controlled := Matrix.single (b,x) (b,x) 1
  have hn : ρ.PosSemidef := by
    simpa [ρ,Matrix.conjTranspose_single] using Matrix.posSemidef_self_mul_conjTranspose ρ
  have hp := (MatrixMap.isCompletelyPositive_mapsPositive _ (hQ K) ρ hn).trace_nonneg.1
  rw [LinearMap.sub_apply,Matrix.trace_sub,selected_trace c _ _ A.tracePreserving hK,
    Complex.sub_re] at hp
  have h₁ : ρ.trace = 1 := Matrix.trace_single_eq_same _ _
  rw [h₁,mul_one,Complex.natCast_re,Complex.zero_re,sub_nonneg] at hp
  refine le_trans (le_of_eq ?_) hp
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,ρ,Matrix.trace_sum,
    Complex.re_sum,unit_trace,slotKraus,mass_abs,raw,Matrix.of_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq I] in
theorem raw_bound (hQ : Subrealizes c A Q) (b : Color) (x y d : T) :
    (∑ j, mass (raw Q j (Matrix.single y d 1) b x)) ≤ N := by
  refine le_trans ?_ (tested_mass hQ (resetK y) (reset_tp y) b x)
  exact Finset.sum_le_sum fun j _ =>
    Finset.single_le_sum (fun i _ => mass_nonneg (raw Q j (resetK y i) b x))
      (Finset.mem_univ d)

omit [DecidableEq I] in
theorem flag_bound (hQ : Subrealizes c A Q) (C : Layout I T) (e b : Color) (x y : T) :
    ∑ j, ∑ i, mass (raw Q j (Matrix.single y (C.E e i) 1) b x) ≤ N := by
  refine le_trans ?_ (tested_mass hQ (resetK y) (reset_tp y) b x)
  refine Finset.sum_le_sum fun j _ => ?_
  let f : I ↪ T := ⟨C.E e,fun i k h => ((flag_inj C _ _ _ _).mp h).2⟩
  let F := fun z => mass (raw Q j (resetK y z) b x)
  have he : ∑ i : I, F (f i) = ∑ z ∈ Finset.univ.map f, F z :=
    (Finset.sum_map _ _ _).symm
  exact he.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => mass_nonneg _))

end QuantumSwitch.Accuracy.Allocation.Physical
