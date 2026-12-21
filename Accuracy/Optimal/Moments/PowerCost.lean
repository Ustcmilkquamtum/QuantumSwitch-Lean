import Accuracy.Optimal.Moments.Normalization

/-! # Scalar estimates in the Haar norm at every permitted order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 650000
variable {k q m : ℕ} [NeZero k] {c e : Bit} {A r B : ℝ} {P : Chain k q}
  {L : Layers} {a : L.Rows (Data k)} {ξ : Packed L k q P.Last}
namespace Chain.DataBounds
variable {D : P.Split} (h : DataBounds D A r)
include h

/-- The Hermitian combination at phase ω is normalized by the original H = q. -/
theorem hermitian_moment (u : Axes k) (hm : 0 < m) (hw : window A*m ≤ k)
    (hne : c ≠ e) {ω : ℂ} (ho : ‖ω‖ = 1) :
    Real.sqrt (waveCost u c e (ω/(q:ℂ)) m P.run) ≤ (rescalePair A * factor A)^m := by
  obtain ⟨L,a,v,ht,_⟩ := h.front_all (Fin.last q)
  have ht' : Tracks (n := q) (X := P.Last) a P.run v := ht
  let z := ω/(q:ℂ)
  let s := rescalePair A
  have hs : 0 < s := rescalePair_pos h.large
  have hp := ht'.power (P := liftOp P.Last ((mix u L q).balanced c e z))
    (G := signal u c e z) (fun {_ _} h => h.signal u c e z) m
  rw [waveCost,hp.size]
  change mag (orbit ((mix u L q).balanced c e z) v m) ≤ _
  rw [scaled_pair _ P.Last _ hs,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  have he := h.endpoint_cost u hm hw hne (scale_match h.large h.full ho).le ht'
  refine le_trans ?_ he
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (mag_nn v)) (Real.exp_pos _).le

/-- Powers in a single orientation, before normalizing by H. -/
theorem oriented_moment (u : Axes k) (hm : 0 < m) (hw : window A*m ≤ k)
    (hne : c ≠ e) :
    Real.sqrt (sizeField ((wave u c e)^[m] P.run)) ≤
      ((16*A*headroom A)*(q:ℝ))^m := by
  obtain ⟨L,a,v,ht,hr⟩ := h.front_all (Fin.last q)
  have ht' : Tracks (n := q) (X := P.Last) a P.run v := ht
  have hp := ht'.power (P := liftOp P.Last ((mix u L q).paired c e))
    (G := wave u c e) (fun {_ _} h => h.wave u c e) m
  have he := h.words u hm hw hne ht' (hr u) (j := m) (by omega) (Product.id P.Last)
  rw [hp.size]
  rw [Matrix.one_mulVec,one_mul,scale_at_load h.large h.full,← mul_pow] at he
  exact he.trans_eq (by congr 1; ring)

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
