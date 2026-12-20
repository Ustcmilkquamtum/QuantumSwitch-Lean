import QuantumSwitch.Gaussian.MeanCap
import Paper.Lower.Flags.Amplitudes
import Paper.Lower.Flags.Normalization

/-!
# Supplement S3.6. The two replacement-pattern estimates

All discarded records and all quantum memory labels remain in the
sum. The bound is also valid for empty active lists and does not use
an upper restriction on the degrees.
-/

open QIT MeasureTheory QuantumSwitch.Haar
open QuantumSwitch.Accuracy.Lower QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Paper.Lower.Pattern QuantumSwitch.Paper.Lower.Flags
noncomputable section
namespace QuantumSwitch.Paper.Lower

def haarConstant : ℝ := Real.sqrt (errorConst 2560024)

theorem haarConstant_pos : 0 < haarConstant :=
  Real.sqrt_pos.mpr (errorConst_pos (by norm_num))

theorem root_error {e x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : e ≤ errorConst 2560024 * 1 * (x^2 + y^2)) :
    Real.sqrt e ≤ haarConstant * (x + y) := by
  have ht := (errorConst_pos (by norm_num : (0:ℝ) ≤ 2560024)).le
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg haarConstant_pos.le (add_nonneg hx hy),h.trans ?_⟩
  rw [mul_one,haarConstant,mul_pow,Real.sq_sqrt ht]
  exact mul_le_mul_of_nonneg_left (by nlinarith) ht

variable {T X L : Register} [Nonempty T] {R : Type}
  [Fintype R] [DecidableEq R] [Nonempty R] (ι : T ↪ T × R)

def haarRate (T R : Type) [Fintype T] [Fintype R] (n m : ℕ) : ℝ :=
  haarConstant * ((Fintype.card R:ℝ) / Fintype.card T +
    degreeCost (Fintype.card (T × R)) n m)

def distance0 {I : Type} [Fintype I] (P : I → Coeffs T R) :=
  Real.sqrt (∫ U : Pairs (T × R), ∑ o, ∑ i, ∑ j,
    ‖v0 P (cols ι U.1) (cols ι U.2) o i j -
      w0 P (cols ι U.1) (cols ι U.2) o i j‖^2 ∂law (T × R))

def distance1 {I : Type} [Fintype I] (P : I → Coeffs T R) :=
  Real.sqrt (∫ U : Pairs (T × R), ∑ o, ∑ i, ∑ j,
    ‖v1 P (cols ι U.1) (cols ι U.2) o i j -
      w1 P (cols ι U.1) (cols ι U.2) o i j‖^2 ∂law (T × R))

theorem polynomial_estimate {I : Type} [Fintype I] {n m : ℕ} (P : I → Coeffs T R)
    (hr : 1000 ≤ Fintype.card R) (ht : Fintype.card R ≤ Fintype.card T)
    (hf : ∀ o a b, BiHom n m (P o a b)) (hb : ∀ U, ∑ o, sizeAt ι (P o) U ≤ 1) :
    distance0 ι P ≤ haarRate T R n m ∧ distance1 ι P ≤ haarRate T R n m := by
  have ho := Gaussian.orbit_bounds ι hr ht
  have h : 2 ≤ Fintype.card R := by omega
  have hx : 0 ≤ (Fintype.card R:ℝ) / Fintype.card T := by positivity
  have hy : 0 ≤ degreeCost (Fintype.card (T × R)) n m := by unfold degreeCost; positivity
  simp only [distance0,distance1,v0_sub,v1_sub,haarRate]
  exact ⟨root_error hx hy (control0 ho h zero_le_one hf hb (fun _ => le_rfl) (fun _ => le_rfl)),
    root_error hx hy (control1 ho h zero_le_one hf hb (fun _ => le_rfl) (fun _ => le_rfl))⟩

theorem haar_estimate {N : ℕ} (c : Comb T X (L.tensor T) N) (e : R ↪ T × T)
    (A B : Finset (Fin N)) (z : T × X → ℂ) (l : L)
    (hr : 1000 ≤ Fintype.card R) (ht : Fintype.card R ≤ Fintype.card T)
    (hd : Disjoint A B) (hz : weight z = 1) :
    let P := F c e A B (Flags.all T N).family z l
    distance0 ι P ≤ haarRate T R A.card B.card ∧
      distance1 ι P ≤ haarRate T R A.card B.card := by
  refine polynomial_estimate ι _ hr ht (F_hom c e A B _ z l hd) ?_
  intro U
  simp only [sizeAt,ev_apply]
  simpa only [Finset.sdiff_empty] using Flags.bounded c l e A B z
    (cols ι U.1) (cols ι U.2) ∅ hz (cols_iso ι U.1) (cols_iso ι U.2)

end QuantumSwitch.Paper.Lower
