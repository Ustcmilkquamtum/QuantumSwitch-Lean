import Accuracy.Optimal.Moderate.PinLayout

/-! # A single matrix element of the three Bell projectors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {A : Type} {t s : Fin n} {C : Protocol k n}
  {M : Machine k n} {D : Fin n → Geometry k}


variable [Fintype A] [DecidableEq A]

def blockEdit (C : Protocol k n) (t s : Fin n) (m l q : Pair k) (U : Batch C A) :=
  unitEdit C ref m A (unitEdit C (stored t) m A (unitEdit C (half t) l A
    (unitEdit C (stored s) l A (unitEdit C (half s) q A (unitEdit C target q A U)))))

theorem terminal_unit (i o : Pair k) (u : State C) :
    changeRef C (Matrix.single i.1 i.2 1) (endOut C (unitEntry o) u) =
      endOut C (unitEntry o) (refMap C (Private k) (unitEntry i) u) := by
  have he : Matrix.single i.1 i.2 1 = unitEntry i := by
    ext x y
    simp [Matrix.single_apply,unitEntry,Prod.ext_iff,eq_comm]
  rw [he,endOut,outMap_ref]
  rfl

theorem block_entry (h : t ≠ s) (m l q : Pair k) (U : Batch C A) (z : Pairs n k) (a : A) :
    entry (blockEdit C t s m l q U) z a =
      if z t = (m.1,l.1) ∧ z s = (l.1,q.1) then
        endOut C (unitEntry q) (refMap C (Private k) (unitEntry m)
          (entry U (update (update z t (m.2,l.2)) s (l.2,q.2)) a))
      else 0 := by
  simp only [blockEdit,unit_ref,unit_first,unit_second,Flow.unit_target,update_self,
    update_idem,update_of_ne h.symm,Prod.ext_iff]
  simp only [apply_ite (changeRef C _),map_zero,← ite_and,and_assoc,terminal_unit]

theorem block_weight (t s : Fin n) (U : Batch C A) :
    overlap U (three C t s U) =
      ((k:ℂ)⁻¹)^3 * ∑ m, ∑ l, ∑ q, overlap U (blockEdit C t s m l q U) := by
  have hw (p : Pair k) (i : Site n) (W : Batch C A) :
      wire C A (unitEdit C i p A W) = cell i p.1 p.2 (wire C A W) := unit_wire i p W
  have hp (V : Batch C A) : overlap U V = overlap (wire C A U) (wire C A V) :=
    (wave_overlap _ _ _).symm
  simp only [hp,three,LinearEquiv.apply_symm_apply,triple,top,middle,lastTest,
    blockEdit,hw,Fintype.sum_prod_type]
  simp only [link_eq ref (stored t),Fintype.card_fin,overlap_smul_right,overlap_sum_right]
  simp only [link_eq (half t) (stored s),map_smul,map_sum,Fintype.card_fin,
    overlap_smul_right,overlap_sum_right]
  simp only [link_eq (half s) target,map_smul,map_sum,Fintype.card_fin,
    overlap_smul_right,overlap_sum_right,← Finset.mul_sum]
  ring

omit [DecidableEq A] in
theorem three_overlap (h : t ≠ s) (U : Batch C A) :
    (weight (three C t s U) : ℂ) = overlap U (three C t s U) := by
  have h₁ := compose_proj (P_proj (T := Fin k) (G := Rest C A) t) (Q_proj t s) (QP h.symm t)
  have h₃ := compose_proj h₁ (R_proj s) (fun x => by simp only [Module.End.mul_apply,
    RP,← QR h])
  rw [three_weight,← wave_overlap (organize C A) U (three C t s U)]
  change _ = overlap (wire C A U) (wire C A (three C t s U))
  rw [three,LinearEquiv.apply_symm_apply]
  exact (h₃.expectation _).symm


end QuantumSwitch.Accuracy.Optimal.Moderate
