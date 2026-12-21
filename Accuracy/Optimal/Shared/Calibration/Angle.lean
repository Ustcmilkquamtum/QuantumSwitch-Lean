import Accuracy.Optimal.Shared.Calibration.Spectrum

/-!
# Short logarithms with controlled central part

Individual eigenangles may be shifted by full turns. The shifts are
chosen jointly so the sum belongs to a single turn, independent of
the dimension.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Real
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

def phase (y : ℝ) : ℂ := Complex.exp ((y:ℂ) * Complex.I)

theorem phase_turn (y : ℝ) (n : ℤ) : phase (y - n * (2*π)) = phase y := by
  unfold phase
  push_cast
  rw [sub_mul,mul_assoc (n:ℂ),Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem angle_mod (y : ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 2*π ∧ phase z = phase y := by
  let n := ⌊y/(2*π)⌋
  have h : (n:ℝ) * (2*π) ≤ y := (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have h' : y < ((n:ℝ)+1) * (2*π) :=
    (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
  exact ⟨_,sub_nonneg.mpr h,by linarith,phase_turn y n⟩

variable {T : Type} [Fintype T]

theorem balance (f : T → ℝ) :
    ∃ φ : T → ℝ, (∀ i, |φ i| ≤ 8) ∧ |∑ i, φ i| ≤ 8 ∧ ∀ i, phase (φ i) = phase (f i) := by
  classical
  choose z hp hq he using fun i => angle_mod (f i)
  let x := ∑ i, z i
  let m := ⌊x/(2*π)⌋₊
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => hp i
  have hy : x ≤ (Fintype.card T:ℝ) * (2*π) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hq i)
  have hm : (m:ℝ) * (2*π) ≤ x :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hm' : x < ((m:ℝ)+1) * (2*π) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hmT : m ≤ Fintype.card T := by
    exact_mod_cast le_of_mul_le_mul_right (hm.trans hy) (show 0 < 2*π by positivity)
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset T).card by simpa using hmT)
  let φ := fun i => z i - if i ∈ s then 2*π else 0
  have hπ := Real.pi_le_four
  refine ⟨φ,fun i => ?_,?_,fun i => ?_⟩
  · unfold φ
    rw [abs_le]
    split <;> constructor <;> linarith [hp i,hq i]
  · have hφ : ∑ i, φ i = x - (m:ℝ) * (2*π) := by
      simp [φ,x,Finset.sum_sub_distrib,hs]
    rw [hφ,abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith
  · unfold φ
    by_cases hi : i ∈ s
    · simpa [hi] using (phase_turn (z i) 1).trans (he i)
    · simp [hi,he]

variable [DecidableEq T]

theorem balanced_unitary (U : Frame T) :
    ∃ (W : Frame T) (φ : T → ℝ), (∀ i, |φ i| ≤ 8) ∧ |∑ i, φ i| ≤ 8 ∧
      U.val = W.val * Matrix.diagonal (fun i => phase (φ i)) * W.valᴴ := by
  obtain ⟨W,f,h⟩ := unitary_spectral U
  obtain ⟨φ,hp,hq,he⟩ := balance f
  refine ⟨W,φ,hp,hq,?_⟩
  simp_rw [he]
  exact h

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
