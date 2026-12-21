import Accuracy.Optimal.Precision.Pool

/-!
# Helper potentials on the actual compressed memories
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Young
open scoped MatrixOrder ComplexOrder Kronecker

variable {R : ℕ} {w : Fin k → ℂ} {η : ℝ}

namespace Pool

variable (P : Pool k)

def value (R : ℕ) (w : Fin k → ℂ) (η : ℝ) : CMatrix (P.space R true) :=
  Iso.back (P.carrier R true).put (liveValue P.n R (P.active true) w η)

def rawValue (R : ℕ) (w : Fin k → ℂ) (η : ℝ) : CMatrix (P.space R false) :=
  Iso.back (P.carrier R false).put (baseValue P.n R (P.active false) w η)

theorem value_lower (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) : 1 ≤ P.value R w η :=
  (P.carrier R true).restrict_lower
    (retained_le_liveValue P.n hr (P.active_proj true) hw ha hb)

theorem rawValue_lower (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    Real.exp (-2 * η * R) • (1 : CMatrix (P.space R false)) ≤ P.rawValue R w η := by
  have h := Iso.back_mono (P.carrier R false).put
    (baseValue_lower P.n hr (P.active_proj false) hw ha hb)
  have he : Iso.back (P.carrier R false).put (Real.exp (-2 * η * R) • P.support R false) =
      Real.exp (-2 * η * R) • (1 : CMatrix (P.space R false)) := by
    rw [Iso.back, Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Carrier.fixed,Carrier.iso]
  exact he.symm.le.trans h

theorem value_empty (R : ℕ) (hw : lengthSq w ≤ 1) (ha : 0 ≤ η) :
    (empty k).value R w η ≤ Real.exp (6 * η * R) • (1 : CMatrix ((empty k).space R true)) := by
  have h := Iso.back_mono ((empty k).carrier R true).put
    (liveValue_empty R ((empty k).active_proj true) hw ha)
  refine h.trans_eq ?_
  erw [Iso.back, Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_one,Carrier.iso]

theorem rawValue_empty (R : ℕ) (w : Fin k → ℂ) (η : ℝ) :
    (empty k).rawValue R w η = 1 := by
  have he : baseValue (empty k).n R ((empty k).active false) w η = 1 :=
    baseValue_empty R _ _ _
  rw [rawValue,he]
  exact Iso.back_one (Carrier.iso _)

theorem empty_space (k R : ℕ) (drop : Bool) : Nonempty ((empty k).space R drop) := by
  classical
  by_contra h
  have hi : IsEmpty ((empty k).space R drop) := not_nonempty_iff.mp h
  have he : (empty k).support R drop = 1 := retained_empty _ _
  have h₁ := ((empty k).carrier R drop).image.trans he
  let x : Words (empty k).n (Fin k) := Fin.elim0
  have h₂ := congrArg (fun A => A x x) h₁
  simp [Matrix.mul_apply] at h₂

variable [NeZero k]

theorem submit_equation (hr : 0 < R) (drop : Bool) (o : P.Outcome R)
    (V : CMatrix (Words (P.next o).n (Fin k))) :
    Iso.back (P.submit drop o) (Iso.back ((P.next o).carrier R drop).put V) =
      Iso.back ((1 : CMatrix (Fin k)) ⊗ₖ (P.carrier R drop).put) (Iso.back (P.raw drop o) V) := by
  rw [← Iso.back_comp,P.submit_open hr,Iso.back_comp]

theorem submit_estimate (hr : 0 < R) (drop : Bool)
    (f : P.Outcome R → ℝ)
    (V : (o : P.Outcome R) → CMatrix (Words (P.next o).n (Fin k)))
    {A : CMatrix (Fin k)} {B : CMatrix (Words P.n (Fin k))}
    (h : ∑ o, f o • Iso.back (P.raw drop o) (V o) ≤ A ⊗ₖ B) :
    ∑ o, f o • Iso.back (P.submit drop o) (Iso.back ((P.next o).carrier R drop).put (V o)) ≤
      A ⊗ₖ (Iso.back (P.carrier R drop).put B) := by
  let E := (1 : CMatrix (Fin k)) ⊗ₖ (P.carrier R drop).put
  have he : Iso.back E (A ⊗ₖ B) =
      A ⊗ₖ Iso.back (P.carrier R drop).put B := by
    unfold E
    rw [Iso.back_kronecker]
    simp [Iso.back]
  refine le_trans ?_ ((Iso.back_mono E h).trans_eq he)
  simp only [P.submit_equation hr]
  simp only [Iso.back,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,E]
  exact le_rfl

theorem submit_value (hr : k ≤ R) (hw : lengthSq w ≤ 1) (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o : P.Outcome R, Iso.back (P.submit true o) ((P.next o).value R w η) ≤
      (P.alive.Q * damp w η * P.alive.Q) ⊗ₖ P.value R w η := by
  have ht : Fintype.card (Fin k) ≤ R := by simpa using hr
  have hp := (P.cubature R).process_bound (P.active_proj true) ht hw ha hb
  have hh : ∑ o : P.Outcome R, (1 : ℝ) • Iso.back (P.raw true o)
      (liveValue (P.next o).n R ((P.next o).active true) w η) ≤
      (P.alive.Q * damp w η * P.alive.Q) ⊗ₖ liveValue P.n R (P.active true) w η := by
    simp only [next_active,one_smul]
    exact hp
  have h := P.submit_estimate (lt_of_lt_of_le (NeZero.pos k) hr) true (fun _ => 1)
    (fun o => liveValue (P.next o).n R ((P.next o).active true) w η) hh
  simp only [one_smul] at h
  exact h

theorem submit_rawValue (hr : k ≤ R) (hw : lengthSq w ≤ 1) (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o : P.Outcome R, (P.cubature R).loss w η o •
      Iso.back (P.submit false o) ((P.next o).rawValue R w η) ≤
        damp w η ⊗ₖ P.rawValue R w η := by
  have ht : Fintype.card (Fin k) ≤ R := by simpa using hr
  have hp := (P.cubature R).process_negative (P.active_proj false) ht hw ha hb
  have he : P.active false = (1 : CMatrix (Fin k)) := rfl
  rw [he, Matrix.one_mul,Matrix.mul_one] at hp
  exact P.submit_estimate (lt_of_lt_of_le (NeZero.pos k) hr) false
    ((P.cubature R).loss w η) (fun o => baseValue (P.next o).n R 1 w η)
    (A := damp w η) (B := baseValue P.n R 1 w η) hp

end Pool

end QuantumSwitch.Accuracy.Optimal.Precision
