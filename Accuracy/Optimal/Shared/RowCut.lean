import QuantumSwitch.Young.Trace
import QuantumSwitch.Young.Bounds
import QuantumSwitch.Young.Resolvent

/-!
# Row cutoff and symmetric subsets

A symmetric subspace on a prescribed set of h+1 positions is orthogonal
to the row cutoff at h. Together with the joint eigenvector result in
Young.Trace this identifies the excluded space, for any tensor alphabet.
-/

open Equiv Matrix QIT
open scoped ComplexConjugate MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {n h : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem move_subset {s t : Finset (Fin n)} (hs : s.card = t.card) :
    ∃ g : Perm (Fin n), s.image g = t := by
  let f : s ≃ t := Finset.equivOfCardEq hs
  let r : {i // i ∉ s} ≃ {i // i ∉ t} := Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl,hs])
  let g := Equiv.subtypeCongr f r
  refine ⟨g,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have e : g j = (f ⟨j,hj⟩).val := by simp [g, Equiv.subtypeCongr, hj]
    rw [e]
    exact (f ⟨j,hj⟩).property
  · rw [Finset.card_image_of_injective _ g.injective,hs]

theorem rowCut_tensor (n h : ℕ) (A : CMatrix T) :
    Commute (rowCut T n h) (Words.tensor (fun _ : Fin n => A)) :=
  rowCut_natural _ (fun g => Yoshida.perm_tensor_commute g A) h

theorem rowCut_le_content (i : Fin n) {x : Fin n → ℝ}
    (hx : Weight (wires T n) x) (hh : (diagram x).rowLen 0 ≤ h) :
    x i < (h : ℝ) := by
  have hu := (hx.admissible (wires_unitary T n)).weight_bounds i
  rw [hx.diagram_eq (wires_unitary T n)] at hh
  rw [← hx.cast_word (wires_unitary T n) i]
  exact_mod_cast (show word x i < (h : ℤ) by omega)

theorem rowCut_kill_content {v : Words n T → ℂ} (i : Fin n)
    (he : X (wires T n) i *ᵥ v = (h : ℝ) • v) :
    rowCut T n h *ᵥ v = 0 := by
  let P := rowCut T n h
  let w := P *ᵥ v
  let A := X (wires T n) i
  have hc : A * P = P * A := by
    unfold A X
    rw [Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (rowCut_perm T n h (swap i j)).symm.eq
  have hw : P *ᵥ w = w := by
    unfold w P
    rw [mulVec_mulVec,rowCut_square]
  have ha : A *ᵥ w = (h : ℝ) • w := by
    unfold w
    rw [mulVec_mulVec,hc,← mulVec_mulVec]
    unfold A
    rw [he,mulVec_smul]
  obtain ⟨R,hR,_⟩ := resolvent (wires_unitary T n)
    (fun z => (shapeOf z).rowLen 0 ≤ h) i 1 (1+(h : ℝ)) (by positivity)
    (fun x hx hh => by linarith [rowCut_le_content i hx hh])
  have hR' : R * ((1+(h : ℝ)) • (1 : CMatrix (Words n T)) - (1+A)*P) = 1 := by
    apply mul_eq_one_comm.mp
    simpa [A,P,rowCut] using hR
  change w = 0
  calc
    w = (R * ((1+(h : ℝ)) • (1 : CMatrix (Words n T)) - (1+A)*P)) *ᵥ w := by
      rw [hR',one_mulVec]
    _ = 0 := by
      rw [← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,
        hw,add_mulVec,one_mulVec,ha,add_smul,one_smul,sub_self,mulVec_zero]

theorem rowCut_kill_symmetric {s : Finset (Fin n)} {v : Words n T → ℂ}
    (hs : s.card = h+1) (hsym : SymmetricOn (wires T n) 1 s v) :
    rowCut T n h *ᵥ v = 0 := by
  have hle : h+1 ≤ n := by
    simpa [hs] using Finset.card_le_univ s
  obtain ⟨g,hg⟩ := move_subset (hs.trans (first_card hle).symm)
  have hf := hsym.map g
  rw [hg] at hf
  let i : Fin n := ⟨h,hle⟩
  have he : X (wires T n) i *ᵥ (wires T n g *ᵥ v) = (h : ℝ) • (wires T n g *ᵥ v) := by
    rw [X,sum_mulVec]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => hf i ?_ j ?_ ?_) ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_succ_self _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_succ_of_lt (show j < i from Finset.mem_Iio.mp hj)⟩
    · exact (Finset.mem_Iio.mp hj).ne'
    · rw [Finset.sum_const,Fin.card_Iio,one_smul,← Nat.cast_smul_eq_nsmul ℝ]
  have hz := rowCut_kill_content i he
  rw [mulVec_mulVec,(rowCut_perm T n h g).eq,← mulVec_mulVec] at hz
  have hz' := congrArg (fun u => wires T n g⁻¹ *ᵥ u) hz
  simpa only [mulVec_mulVec,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul,one_mulVec,mulVec_zero] using hz'

theorem rowCut_kernel (T : Type) [Fintype T] [DecidableEq T] (n h : ℕ) :
    LinearMap.ker (rowCut T n h).toLin' = symmetrySpan (wires T n) 1 (h+1) := by
  apply le_antisymm
  · intro v hv
    apply outside_rows T n h
    have hh : rowCut T n h *ᵥ v = 0 := hv
    exact ⟨v, by rw [toLin'_apply,sub_mulVec,one_mulVec,hh,sub_zero]⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨s,hs,hv⟩
    exact rowCut_kill_symmetric hs hv

end QuantumSwitch.Accuracy.Optimal.Shared
