import Accuracy.Optimal.Moments.Initialize

/-! # A one-step bound expressed entirely on physical fields -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem pay_step (u : Axes k) (i : Fin q) (hm : 0 < m) (hm' : 64*constantRate A*m ≤ k)
    {c e : Bit} (hne : c ≠ e) {z : ℂ}
    (hz : ‖z‖ ≤ strength k (width A (load q k)) A (constantRate A)) :
    let s := -stepWidth k m (load q k)/2
    quality u c e z m (P.atCut u s i.succ) ≤
      (1+6*((m:ℝ)/q)) * quality u c e z m (P.atCut u s i.castSucc) := by
  dsimp only
  have hl := zero_lt_one.trans_le h.full
  obtain ⟨L,a,v,ht,hr⟩ := h.weighted u i.castSucc
    (show -stepWidth k m (load q k)/2 ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold stepWidth; positivity)) (by norm_num))
  have sc := h.scale hm' hz
  let F := u.jointProbes i.val (L.rep (Data k)) h.width_bound (L.law _)
  have hv := hr.prepared h.width_bound F rfl (exponent_nn h.large) hm' hne sc.phase_bound
  have hw := (hr.slot (D.iso i) u).prepared h.width_bound F rfl (exponent_nn h.large)
    hm' hne sc.phase_bound
  have hstep := Slot.Stage.pay h.width_bound sc hm hne (D.iso i) (h.localGood i) v hv hw
  rw [load_id] at hstep
  have hf := ((ht.memory (Y := (D.slot i).FrontReg) (D.slot i).pre).memory
    (Y := (D.slot i).FrontReg) (strengthChange ((D.slot i).screen u)
      (-stepWidth k m (load q k)/2)))
  rw [spect_strength (X := (D.slot i).FrontReg)] at hf
  rw [D.atCut_succ,(D.slot i).finish_quality u hf (D.iso i),ht.quality]
  exact hstep

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
