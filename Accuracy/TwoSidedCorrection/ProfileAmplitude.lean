import Accuracy.TwoSidedCorrection.ProfileBox
import Accuracy.TwoSidedCorrection.PortState
import Accuracy.TwoSidedCorrection.SineProfile

/-!
# The amplitudes and the common normalization in the sine profile

We use a one-dimensional normalized sine raised to the sixth power.
On removing one box only its own factor changes, including at the
boundary where the preceding value is zero.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Young Finset Ports SineProfile

noncomputable section

variable {d L n i : ℕ} {ν : YoungDiagram} {c : ℝ}

structure Normal (L : ℕ) (c : ℝ) : Prop where
  positive : 0 < c
  normalized : ∑ j ∈ Icc 1 L, profile L c j ^ 2 = 1

theorem exists_normal (hL : 0 < L) : ∃ c, Normal L c := by
  let p := ∑ j ∈ Icc 1 L, profile L 1 j ^ 2
  have hp : 0 < p := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨1, mem_Icc.mpr ⟨le_rfl,hL⟩, pow_pos (profile_pos one_pos le_rfl hL) _⟩
  refine ⟨(Real.sqrt p)⁻¹, by positivity, ?_⟩
  have he (j : ℕ) : profile L (Real.sqrt p)⁻¹ j ^ 2 =
      p⁻¹ * profile L 1 j ^ 2 := by
    rw [profile, profile, mul_pow, inv_pow, Real.sq_sqrt hp.le, one_mul]
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ hp.ne'

def atom (d L : ℕ) (c : ℝ) (ν : YoungDiagram) (i : ℕ) : ℝ :=
  if offset d L i < ν.rowLen i ∧ ν.rowLen i ≤ offset d L i + L then
    profile L c (ν.rowLen i - offset d L i) else 0

def amplitude (d L : ℕ) (c : ℝ) (ν : YoungDiagram) : ℝ :=
  if ν.colLen 0 ≤ d then ∏ i ∈ range d, atom d L c ν i else 0

theorem amplitude_nonneg (h : Normal L c) (ν : YoungDiagram) :
    0 ≤ amplitude d L c ν := by
  have hc := h.positive
  unfold amplitude
  split
  · exact prod_nonneg fun i _ => by unfold atom profile; split <;> positivity
  exact le_rfl

theorem amplitude_ne (h : Normal L c) :
    amplitude d L c ν ≠ 0 ↔ InBox d L ν := by
  constructor
  · intro ha
    have hh : ν.colLen 0 ≤ d := by
      by_contra he
      exact ha (ite_eq_right he)
    refine ⟨hh, fun i hi => ?_⟩
    by_contra he
    apply ha
    rw [amplitude, ite_eq_left hh]
    exact prod_eq_zero hi (ite_eq_right he)
  intro hb
  rw [amplitude, ite_eq_left hb.height]
  apply (prod_pos ?_).ne'
  intro i hi
  have ht := hb.bound i hi
  rw [atom, ite_eq_left ht]
  exact profile_pos h.positive (by omega) (by omega)

theorem family (h : Normal L c) (hL : 0 < L) : Family d n (amplitude d L c) := by
  intro ν hv
  exact ((amplitude_ne h).mp (mem_occupied.mp hv).2).full hL

theorem diagram_atom (j : Box d L) (i : Fin d) :
    atom d L c (diagram j) i = profile L c (j i).val := by
  rw [atom, ite_eq_left ((in_box j).bound i (mem_range.mpr i.isLt)), diagram_row, lengthAt,
    Nat.add_sub_cancel_left]

theorem diagram_amplitude (j : Box d L) :
    amplitude d L c (diagram j) = ∏ i, profile L c (j i).val := by
  rw [amplitude, ite_eq_left (in_box j).height, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl (fun i _ => diagram_atom j i)

def step (L : ℕ) (c : ℝ) (j : ℕ) := profile L c (j-1) / profile L c j

theorem atom_removed (j : Box d L) (hL : 0 < L) (i : Fin d) :
    atom d L c (shrink (diagram j) i) i = profile L c ((j i).val - 1) := by
  have hd := ((in_box j).full hL).removable i (mem_range.mpr i.isLt)
  have he := (add_shrink hd).row i
  rw [ite_eq_left rfl, diagram_row, lengthAt] at he
  obtain ⟨ha,hb⟩ := mem_Icc.mp (j i).property
  unfold atom
  split
  · rw [show (shrink (diagram j) i).rowLen i - offset d L i = (j i).val - 1 by omega]
  rw [show (j i).val - 1 = 0 by omega, profile_zero]

theorem amplitude_removed (h : Normal L c) (hL : 0 < L) (j : Box d L) (i : Fin d) :
    amplitude d L c (shrink (diagram j) i) =
      amplitude d L c (diagram j) * step L c (j i).val := by
  have hi := mem_range.mpr i.isLt
  have hs := (in_box j).full hL
  have he := add_shrink (hs.removable i hi)
  have ht : ∏ k ∈ (range d).erase i.val, atom d L c (shrink (diagram j) i) k =
      ∏ k ∈ (range d).erase i.val, atom d L c (diagram j) k := by
    refine prod_congr rfl fun k hk => ?_
    have hh := he.row k
    rw [ite_eq_right (mem_erase.mp hk).1, add_zero] at hh
    rw [atom, atom, hh]
  rw [amplitude, ite_eq_left (hs.shrink_height hi), amplitude, ite_eq_left hs.height,
    ← mul_prod_erase _ _ hi, ← mul_prod_erase _ (atom d L c (diagram j)) hi,
    ht, atom_removed j hL i, diagram_atom j i, step]
  have hp := profile_pos h.positive (mem_Icc.mp (j i).property).1 (mem_Icc.mp (j i).property).2
  field_simp

theorem missing_iff (h : Normal L c) (hL : 0 < L) (j : Box d L) (i : Fin d) :
    amplitude d L c (grow (diagram j) i) = 0 ↔ (j i).val = L := by
  have hi := mem_range.mpr i.isLt
  have hs := in_box j
  have ha := add_grow (hs.up hL hi)
  rw [← not_ne_iff, amplitude_ne h]
  constructor
  · intro hn
    by_contra he
    apply hn
    refine ⟨(hs.grown hL hi).height, fun k hk => ?_⟩
    rw [ha.row]
    by_cases ht : k = i.val
    · subst k
      rw [ite_eq_left rfl, diagram_row, lengthAt]
      have := mem_Icc.mp (j i).property
      omega
    rw [ite_eq_right ht, add_zero]
    exact hs.bound k hk
  intro he hn
  have hu := (hn.bound i hi).2
  rw [ha.row, ite_eq_left rfl, diagram_row, lengthAt, he] at hu
  omega

end

end QuantumSwitch.Accuracy.TwoSided.Profile
