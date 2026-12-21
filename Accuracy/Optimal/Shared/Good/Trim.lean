import Accuracy.Optimal.Shared.Good.Mask

/-! # First-row cutoffs characterized by rank-one occupations -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Young (rowCut)

theorem masked_trim (h : ℕ) (t : Mask q) (ht : h+1 ≤ t.card) (v : Fin k → ℂ) :
    masked t (factor (ray v) 1) * trim k q h = 0 := by
  rw [masked_band,trim,band_mul]
  symm
  refine band_ext _ (fun s p z => ?_) (fun s u _ p z => rfl)
  rw [selected]
  split
  next hs =>
    have he := cut_masked_zero (localSet s t) (ht.trans_eq (local_card hs).symm)
      (Nat.succ_pos h) v
    rw [Nat.add_sub_cancel] at he
    simp only [cap,← Matrix.mul_kronecker_mul,he,zero_kronecker,Matrix.zero_apply]
  rw [Matrix.zero_mul,Matrix.zero_apply,Matrix.zero_apply]

theorem strip_action {T W : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (A : CMatrix T) (x : T × W → ℂ) (w : W) :
    (fun i => ((A ⊗ₖ (1 : CMatrix W)) *ᵥ x) (i,w)) =
      A *ᵥ (fun i => x (i,w)) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]

theorem cell_fixed [NeZero k] {s : Mask q} (h : ℕ) (x : Cell k s → ℂ)
    (hx : ∀ t : Finset (Fin s.card), t.card = h+1 → ∀ v : Fin k → ℂ,
      (masked t (ray v) ⊗ₖ (1 : CMatrix (Words s.card (Data k)))) *ᵥ x = 0) :
    cap (Fin k) (Data k) s.card h *ᵥ x = x := by
  obtain ⟨F⟩ := rowRule_exists (Fin k) s.card
  suffices he : ∀ w, rowCut (Fin k) s.card h *ᵥ (fun i => x (i,w)) = fun i => x (i,w) by
    funext ⟨i,w⟩
    exact congrFun ((strip_action _ x w).trans (he w)) i
  intro w
  apply rowCut_fixed_of_sym_zero
  intro t ht
  rw [← F.complete le_rfl t,Matrix.smul_mulVec,Matrix.sum_mulVec]
  have he (j : Fin F.size) : masked t (ray (F.sample j)) *ᵥ (fun i => x (i,w)) = 0 := by
    rw [← strip_action,hx t ht]
    rfl
  simp only [Matrix.smul_mulVec,he,smul_zero,Finset.sum_const_zero]

theorem trim_fixed [NeZero k] (h : ℕ) (x : Tape k q → ℂ)
    (hx : ∀ t : Mask q, t.card = h+1 → ∀ v : Fin k → ℂ,
      masked t (factor (ray v) 1) *ᵥ x = 0) :
    trim k q h *ᵥ x = x := by
  have he (s : Mask q) : slice s (trim k q h *ᵥ x) = slice s x := by
    rw [trim,slice_band]
    refine cell_fixed h (slice s x) fun t ht v => ?_
    have hz := congrArg (slice s) (hx (fullSet s t) ((full_card _ _).trans ht) v)
    rw [masked_band,slice_band,selected,ite_eq_left (full_subset _ _),local_full] at hz
    exact hz
  funext i
  obtain ⟨⟨s,p⟩,rfl⟩ := (layout k q).surjective i
  exact congrFun (he s) p

end QuantumSwitch.Accuracy.Optimal.Shared.Good
