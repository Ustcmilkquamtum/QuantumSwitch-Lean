import Accuracy.Optimal.Directional.Measurement

/-! # Finite and general external measurements in the two directions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable {X Y : Register}

def bellRead (f : Tape k n × X → ℂ) (J : Matrix (Fin k × Y) X ℂ)
    (d : Bit) (v : Fin k → ℂ) := bill (B n d v) J f

def signedRead (f : Tape k n × X → ℂ) (J : Matrix (Fin k × Y) X ℂ)
    (c d : Bit) (x v : Fin k → ℂ) :=
  weight ((C n c d x v ⊗ₖ (1 : CMatrix Y)) *ᵥ branch J f)

theorem signed_bill (f : Tape k n × X → ℂ) (J : Matrix (Fin k × Y) X ℂ)
    (c d : Bit) (x v : Fin k → ℂ) :
    signedRead f J c d x v = bill ((C n c d x v)ᴴ * C n c d x v) J f :=
  (bill_gram _ _ _).symm

namespace Uniform

variable {f : Tape k n × X → ℂ} {c d : Bit} {L H : ℝ}

theorem finite (u : Uniform f c d L H) {I : Type} [Fintype I] {Y : I → Register}
    (J : (i : I) → Matrix (Fin k × Y i) X ℂ) (ht : (∑ i, (J i)ᴴ * J i) ≤ 1)
    (x v : I → Fin k → ℂ) (hx : ∀ i, weight (x i) = 1) (hv : ∀ i, weight (v i) = 1) :
    (∑ i, bellRead f (J i) d (v i)) ≤ H * (1+L/k) ∧
    (∑ i, signedRead f (J i) c d (x i) (v i)) ≤ H * (1+L/k) := by
  obtain ⟨P,Q,hp,hq,db,dc,cp,cq,_⟩ := u
  have ht' : (∑ i, (1:ℝ) • ((J i)ᴴ * J i)) ≤ 1 := by simpa using ht
  constructor
  · simpa only [one_mul,bellRead] using (weighted hq f _ (fun i => db _ (hv i))
      J (fun _ => 1) (fun _ => zero_le_one) ht').trans cq
  simpa only [one_mul,signed_bill] using (weighted hp f _ (fun i => dc _ _ (hx i) (hv i))
      J (fun _ => 1) (fun _ => zero_le_one) ht').trans cp

theorem finite_basis [NeZero k] (u : Uniform f c d L H)
    {I : Type} [Fintype I] {Y : I → Register}
    (J : (i : I) → Matrix (Fin k × Y i) X ℂ) (ht : (∑ i, (J i)ᴴ * J i) ≤ 1)
    (x v : Fin k → I → Fin k → ℂ)
    (hx : ∀ a i, weight (x a i) = 1) (hv : ∀ a i, weight (v a i) = 1) :
    (∑ i, ∑ a, signedRead f (J i) c d (x a i) (v a i)) ≤ H * (k+L) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ => (u.finite J ht (x a) (v a) (hx a) (hv a)).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Register}

theorem bell [NeZero k] (u : Uniform f c d L H) (J : (i : Ω) → Matrix (Fin k × Y i) X ℂ)
    (hi : Integrable (fun z => (J z)ᴴ * J z) μ) (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (v : Ω → Fin k → ℂ) (hv : ∀ i, weight (v i) = 1)
    (hm : AEStronglyMeasurable (fun z => bellRead f (J z) d (v z)) μ) :
    Integrable (fun z => bellRead f (J z) d (v z)) μ ∧
    (∫ z, bellRead f (J z) d (v z) ∂μ) ≤ H * (1+L/k) := by
  obtain ⟨_,_,_,hq,db,_,_,cq,_⟩ := u
  obtain ⟨h,b⟩ := average hq f _ (fun i => B_nonneg n d (hv i)) (fun i => db _ (hv i))
    J hi ht hm
  exact ⟨h,b.trans cq⟩

theorem signed (u : Uniform f c d L H) (J : (i : Ω) → Matrix (Fin k × Y i) X ℂ)
    (hi : Integrable (fun z => (J z)ᴴ * J z) μ) (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (x v : Ω → Fin k → ℂ) (hx : ∀ i, weight (x i) = 1) (hv : ∀ i, weight (v i) = 1)
    (hm : AEStronglyMeasurable (fun z => signedRead f (J z) c d (x z) (v z)) μ) :
    Integrable (fun z => signedRead f (J z) c d (x z) (v z)) μ ∧
    (∫ z, signedRead f (J z) c d (x z) (v z) ∂μ) ≤ H * (1+L/k) := by
  obtain ⟨_,_,hp,_,_,dc,cp,_,_⟩ := u
  simp_rw [signed_bill] at hm ⊢
  obtain ⟨h,b⟩ := average hp f _ (fun _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)
    (fun i => dc _ _ (hx i) (hv i)) J hi ht hm
  exact ⟨h,b.trans cp⟩

theorem basis [NeZero k] (u : Uniform f c d L H) (J : (i : Ω) → Matrix (Fin k × Y i) X ℂ)
    (hi : Integrable (fun z => (J z)ᴴ * J z) μ) (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (x v : Fin k → Ω → Fin k → ℂ)
    (hx : ∀ a i, weight (x a i) = 1) (hv : ∀ a i, weight (v a i) = 1)
    (hm : ∀ a, AEStronglyMeasurable (fun z => signedRead f (J z) c d (x a z) (v a z)) μ) :
    Integrable (fun z => ∑ a, signedRead f (J z) c d (x a z) (v a z)) μ ∧
    (∫ z, ∑ a, signedRead f (J z) c d (x a z) (v a z) ∂μ) ≤ H * (k+L) := by
  have he (a : Fin k) := u.signed J hi ht (x a) (v a) (hx a) (hv a) (hm a)
  refine ⟨integrable_finsetSum _ fun a _ => (he a).1,?_⟩
  rw [integral_finsetSum _ fun a _ => (he a).1]
  refine (Finset.sum_le_sum (fun a _ => (he a).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  field_simp

end Uniform

end QuantumSwitch.Accuracy.Optimal.Directional
