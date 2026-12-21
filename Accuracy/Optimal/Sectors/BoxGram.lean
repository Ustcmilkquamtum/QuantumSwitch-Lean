import Accuracy.Optimal.Sectors.Box

/-! # Diagonal pullback after a change of the B frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K : ℕ}
namespace Second

variable (F : Frames k K) (g : CMatrix (Data k))

/-- The trace of a single group of k columns. -/
def mass (c : Bit) := ∑ i, weight (fun j => g j (c,i))

theorem mass_trace (c : Bit) :
    (mass g c : ℂ) = ∑ i, (gᴴ*g) (c,i) (c,i) := by
  rw [mass,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (overlap_self (fun j => g j (c,i))).symm

theorem dark_pair (u v : Code k K) :
    (∑ e, ∑ y, conj (dark F g e y u) * dark F g e y v) =
      (k : ℂ)⁻¹ * ∑ i, ∑ j, overlap (screenB F g u i) (screenB F g v j) *
        overlap (payloadB k K u i) (payloadB k K v j) := by
  simp only [dark,Matrix.of_apply,tensor_pair,conj_bell,bell_sq]

theorem dark_trace [NeZero k] (u v : Code k K) :
    (∑ e, ∑ y, conj (dark F g e y u) * dark F g e y v) =
      if u = v then if u.2.1 = 0 then 1 else (k:ℂ)⁻¹ * mass g u.2.2.1 else 0 := by
  rcases u with ⟨a,r,c,x⟩
  rcases v with ⟨b,t,d,y⟩
  fin_cases r <;> fin_cases t
  · simpa [dark,screenB,emission] using emission_orthogonal F.T F.VB (s := 2)
      (by decide) (normal_B k K) (a,0,c,x) (b,0,d,y)
  · rw [dark_pair]
    simp [screenB,screen,stage,Precision.axis,embed_pair]
  · rw [dark_pair]
    simp [screenB,screen,stage,Precision.axis,embed_pair]
  rw [dark_pair]
  by_cases ha : a = b
  · subst b
    by_cases hc : c = d
    · subst d
      by_cases hx : x = y
      · subst y
        simp [screenB,embed_pair,payloadB,xy,mul_ite,mass,overlap_self,
          Complex.ofReal_sum]
      simp [screenB,payloadB,xy,hx]
    simp [screenB,payloadB,hc]
  simp [screenB,embed_pair,ha]

theorem core_trace [NeZero k] (u v : Code k K) :
    (∑ e, ∑ y, conj (core F g e y u) * core F g e y v) =
      if u = v then if u.2.1 = 0 then 1 else
        ((1:ℂ) + (k:ℂ)⁻¹ * mass g u.2.2.1)/2 else 0 := by
  have he : (∑ e, ∑ y, conj (core F g e y u) * core F g e y v) =
      conj (Precision.coeff u.2.1) * Precision.coeff v.2.1 *
        (∑ e, ∑ y, conj (dark F g e y u) * dark F g e y v) +
      (bell 2 * bell 2) * overlap (bright F u) (bright F v) := by
    rw [Fintype.sum_sum_type]
    simp only [core,Sum.elim_inl,Sum.elim_inr,Matrix.of_apply,map_mul,conj_bell,
      Fintype.sum_unique,overlap,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,dark_trace,bright_pair]
  by_cases h : u = v
  · subst v
    rcases u with ⟨a,r,c,x⟩
    fin_cases r <;> norm_num [Precision.coeff,bell_sq]
    ring
  simp [h]

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
