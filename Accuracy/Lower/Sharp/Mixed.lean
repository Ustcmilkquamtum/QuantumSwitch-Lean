import Accuracy.Lower.Sharp.Disk
import Accuracy.Lower.Sharp.Entry
import Accuracy.Lower.Mixed

/-!
# Both inequalities and the exact mixed derivative in (qubit-mixed)

The same Kraus expansion is used at every point of the closed bidisk.
The input has two orthogonal reference flags. Neither the coefficient nor
its error estimate uses an approximate projection of the private state.
-/

open Matrix QIT Function QuantumSwitch.Circuit
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

variable {M N : ℕ} {c : SwitchCircuit Qubit M N} {ε : ℝ}

def response (c : SwitchCircuit Qubit M N) (z w : ℂ) : ℂ :=
  sample c (vary (names isA Finset.univ)
    (vary (names (other isA) Finset.univ) (fun _ => dephase) up down w) up down z)

def discrepancies (c : SwitchCircuit Qubit M N) : Set ℝ :=
  {x | ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ x = ‖response c z w - z*w‖}

theorem response_bound (h : c.Simulates ε) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖response c z w - z*w‖ ≤ 2*ε := by
  obtain ⟨X,hX⟩ := disk_physical hz
  obtain ⟨Y,hY⟩ := disk_physical hw
  have hb := complete_entry (h X Y) (0,1) (0,0) (0,1) (0,0)
  rw [ideal hX hY] at hb
  have hf : vary (names (isA : Slots M N → Bool) Finset.univ)
      (vary (names (other isA) Finset.univ) (fun _ => dephase) up down w) up down z =
      fun s => (Sum.elim (fun _ => X) (fun _ => Y) s).map := by
    funext r
    cases r <;> simp [vary, isA, other, hX, hY, disk]
  rw [response, hf]
  exact hb

theorem mixed_derivative (t : Plan c) :
    wir (fun w => wir (fun z => response c z w)) =
      t.correlation isA + t.correlation (other isA) := by
  have eq := t.pair_response (other isA)
  rw [other_other] at eq
  simp only [response, extract_twice (sample_linear c isA) (sample_linear c (other isA))
    (names_disjoint _ _), eq, add_comm]

private theorem axes {S : Type} [DecidableEq S] (s : Finset S) (R : S → LocalMap)
    (b : Bool) (t : ℝ) :
    vary s R up down ((t:ℂ) * phase b) = perturb s R (direction up down b) t := by
  cases b <;> simp [phase, vary_real, vary_imag, direction]

theorem mixed_of_bound (t : Plan c) (hm : 0 < M) (hn : 0 < N) {δ : ℝ}
    (hd : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖response c z w - z*w‖ ≤ δ) :
    ‖t.correlation isA + t.correlation (other isA) - 1‖ ≤ (M:ℝ)*N*δ := by
  have he := sharp_mixed_response (sample_linear c isA) (sample_linear c (other isA))
    (names_disjoint _ _) (by rw [names_A]; exact hm) (by rw [names_B]; exact hn)
    (fun _ => dephase) up down (ε := δ)
  have eq := t.pair_response (other isA)
  rw [other_other] at eq
  simp only [eq, names_B, names_A] at he
  rw [add_comm, mul_comm (M:ℝ), mul_assoc]
  apply he
  intro a b u v hu hv
  have h (x : ℝ) (k : Bool) : ‖(x:ℂ) * phase k‖ = |x| := by
    cases k <;> simp [phase]
  simpa only [response, axes] using
    hd (u * phase a) (v * phase b) ((h _ _).trans_le hu) ((h _ _).trans_le hv)

theorem mixed_supremum (t : Plan c) (h : c.Simulates ε) (hm : 0 < M) (hn : 0 < N) :
    ‖t.correlation isA + t.correlation (other isA) - 1‖ ≤
      (M:ℝ)*N*sSup (discrepancies c) ∧
      (M:ℝ)*N*sSup (discrepancies c) ≤ 2*M*N*ε := by
  have hu : ∀ x ∈ discrepancies c, x ≤ 2*ε := by
    rintro _ ⟨z,w,hz,hw,rfl⟩
    exact response_bound h hz hw
  have hp : (discrepancies c).Nonempty :=
    ⟨_,0,0,by simp,by simp,rfl⟩
  refine ⟨mixed_of_bound t hm hn ?_, ?_⟩
  · intro z w hz hw
    exact le_csSup (show BddAbove (discrepancies c) from ⟨2*ε,hu⟩) ⟨z,w,hz,hw,rfl⟩
  · refine (mul_le_mul_of_nonneg_left (csSup_le hp hu)
      (show 0 ≤ (M:ℝ)*N by positivity)).trans_eq ?_
    ring

theorem mixed (t : Plan c) (h : c.Simulates ε) (hm : 0 < M) (hn : 0 < N) :
    ‖t.correlation isA + t.correlation (other isA) - 1‖ ≤ 2*M*N*ε := by
  obtain ⟨h₁,h₂⟩ := mixed_supremum t h hm hn
  exact h₁.trans h₂

end QuantumSwitch.Accuracy.Lower.Sharp
