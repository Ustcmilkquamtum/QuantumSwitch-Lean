import Accuracy.Optimal.Moments.Readout

/-! # A high Gaussian moment for each fixed pair of normalized directions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def readCost (u : Axes k) (c e : Bit) (v : Packed L k n X) (m : ℕ) (x : Sample k) :=
  weight (liftOp X (shot u L n c e x) ^m *ᵥ observed v x)

omit [NeZero k] in
theorem readIntegral (u : Axes k) (c e : Bit) (v : Packed L k n X) (m : ℕ) :
    Integrable (readCost u c e v m) (standard (Data k × Data k)) ∧
      (∫ x, readCost u c e v m x ∂standard (Data k × Data k)) =
        energy (moment (mix u L n) c e m m (gauge L k n) (fun _ => (1 : CMatrix X))) v := by
  let U := rawMoment (mix u L n) c e m m (gauge L k n) (fun _ => (1 : CMatrix X))
  have hu : PolyK U := poly_raw c e m m (PolyK.const _) (gauge_law u L n).poly
  have h : Expect (U ∘ collectiveK) (MeanK U) := ⟨hu.int,rfl⟩
  have he : readCost u c e v m = fun x => energy ((U ∘ collectiveK) x) v := by
    funext x
    rw [readCost,observed,Matrix.mulVec_mulVec,← energy_gram,read_gram]
    rfl
  rw [he]
  exact h.pair v v

def readRate (A : ℝ) := 32 * A * headroom A ^2

theorem readScale (ha : 1 ≤ A) (hl : 1 ≤ load q k) :
    2*sizeScale k (width A (load q k))*headroom A^2 = readRate A * q := by
  rw [sizeScale,width_sq ha hl,readRate]
  conv_rhs => rw [← load_id (k := k) q]
  ring

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem read_bound (u : Axes k) (hm : 0 < m) (h₁ : 4*m ≤ k)
    (hw : window A*((m+m:ℕ):ℝ) ≤ k) {c e : Bit} (hne : c ≠ e)
    {v : Packed L k q P.Last} (ht : Tracks a P.run v)
    (hr : Ready (mix u L q) (width A (load q k)) (exponent A) v) :
    (∫ x, readCost u c e v m x ∂standard (Data k × Data k)) ≤ ((readRate A*q)^m)^2 := by
  have hv := (gauge_law u L q).diagonal hne h₁ (h.words u (by omega) hw hne ht hr)
  rw [(readIntegral u c e v m).2,energy]
  refine (Complex.re_le_norm _).trans (hv.trans_eq ?_)
  rw [← readScale h.large h.full,mul_pow _ (headroom _ ^2),← pow_mul,
    show 2*m = m+m by omega]

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
