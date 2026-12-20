import QuantumSwitch.Haar.SwapPullback

/-!
# Exact two-copy Haar channel on the identity and swap
-/

open QIT Matrix MeasureTheory Finset
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Swap

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

def action (U : Frame (K × R)) := pull (opBlock (cols ι U))

omit [Nonempty K] [Nonempty R] in
theorem action_one (U : Frame (K × R)) : action ι U 1 = 1 :=
  pull_one _ (cols_iso ι U)

theorem action_integrable :
    Integrable (fun U => action ι U (flip K)) unitaryHaarMeasure :=
  (pull_continuous ι).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_entry (a b c d : K) :
    (∫ U, action ι U (flip K) ∂unitaryHaarMeasure) (a,b) (c,d) =
      average (ι a) (ι b) (ι c) (ι d) := by
  have he : (∫ U, action ι U (flip K) (a,b) (c,d) ∂unitaryHaarMeasure) =
      (∫ U, action ι U (flip K) ∂unitaryHaarMeasure) (a,b) (c,d) :=
    (Matrix.entryLinearMap ℂ ℂ (a,b) (c,d)).toContinuousLinearMap.integral_comp_comm
      (action_integrable ι)
  rw [← he]
  let f (y x : K × R) (U : Frame (K × R)) := conj (mon x y (ι a) (ι b) U) *
    mon (y.1,x.2) (x.1,y.2) (ι c) (ι d) U
  have hi (y x : K × R) : Integrable (f y x) unitaryHaarMeasure :=
    integrable ((regular _ _ _ _).continuous.star.mul (regular _ _ _ _).continuous)
  simp_rw [action,pull_flip]
  change (∫ U, ∑ y, ∑ x, f y x U ∂unitaryHaarMeasure) =
    ∑ y, ∑ x, ∫ U, f y x U ∂unitaryHaarMeasure
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hi y x))]
  exact Finset.sum_congr rfl fun y _ => integral_finsetSum _ fun x _ => hi y x

theorem integral_swap (hr : 2 ≤ Fintype.card R) :
    (∫ U, action ι U (flip K) ∂unitaryHaarMeasure) =
      (alpha (Fintype.card K) (Fintype.card R) : ℂ) • (1 : CMatrix (K × K)) +
      (beta (Fintype.card K) (Fintype.card R) : ℂ) • flip K := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [integral_entry,average_eq _ _ _ _ hr]
  simp only [δ,ι.injective.eq_iff,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,flip,Matrix.submatrix_apply,Prod.swap_prod_mk,id_eq,Prod.mk.injEq]
  have aux (x y z w : K) : (if x = z then (1:ℂ) else 0) *
      (if y = w then 1 else 0) = if x=z ∧ y=w then 1 else 0 := by
    by_cases hx : x = z <;> simp [hx]
  simp only [aux,and_comm]

end QuantumSwitch.Haar.Swap
