import Accuracy.Optimal.Program.Spent

/-! # The trace control of the retired directions, including impossible records -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R n : ℕ} [NeZero k] {ρ : ℝ} {F : CMatrix (Data k)}
variable {J : Type} [Fintype J]
  (D : J → Bank k 0) (f : (z : J) → CMatrix (Data k) → (D z).bundle R → ℂ)

open scoped Classical

theorem invalid (h : Reach k R ρ F n (evaluate D f F)) (z : J)
    (he : ¬ (D z).charge R 0 n) : weight (f z F) = 0 := by
  let e (i : J) := energy (excess k R n (D i)) (f i F)
  have hz (i : J) : 0 ≤ e i := by
    unfold e excess
    split
    · simp [energy]
    rw [energy_one]
    exact weight_nonneg _
  have hd : e z = weight (f z F) := by simp [e,excess,he,energy_one]
  exact le_antisymm (hd.ge.trans ((Finset.single_le_sum (f := e) (fun i _ => hz i)
    (Finset.mem_univ z)).trans_eq h.guard)) (weight_nonneg _)

/-- Empty histories contribute nothing to the density. Give them the empty
retirement record when bounding the trace. -/
def used (n R : ℕ) (z : J) (g : Bit) :=
  if (D z).charge R 0 n then retired D z g else (0 : CMatrix (Fin k))

omit [NeZero k] [Fintype J] in
theorem used_positive (n R : ℕ) (z : J) (g : Bit) : 0 ≤ used D n R z g := by
  unfold used
  split
  · exact Survivor.positive _
  exact le_rfl

omit [Fintype J] in
theorem used_trace (hr : k ≤ R) (hm : n ≤ k*R) (z : J) (g : Bit) :
    (used D n R z g).trace.re ≤ k := by
  unfold used
  split
  · rename_i hc
    let P := D z (bx 0 g)
    have hc' : P.cost R ≤ n := hc.2 (some g)
    have hd : P.alive.count ≤ k :=
      le_of_mul_le_mul_right
        ((Nat.le_add_left _ _).trans (hc'.trans hm)) ((NeZero.pos k).trans_le hr)
    exact P.alive.total.trans (Nat.cast_le.mpr hd)
  simp

omit [NeZero k] [Fintype J] in
theorem used_upper {Z : CMatrix (Data k)} {t u : ℝ} (ht : 0 < t) (z : J)
    (h : upper R t u (used D n R z) Z) :
    upper R t u (retired D z) Z := by
  by_cases he : (D z).charge R 0 n
  · have he' : used D n R z = retired D z := funext fun g => by simp [used,he]
    rwa [he'] at h
  constructor
  · intro g
    refine (h.1 g).trans ?_
    apply smul_le_smul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    simp only [used,ite_eq_right he]
    exact Survivor.positive _
  exact fun Q hq _ => h.2 Q hq (fun _ => by simp [used,he])

end QuantumSwitch.Accuracy.Optimal.Program
