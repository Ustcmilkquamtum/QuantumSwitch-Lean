import Accuracy.Lower.Frame.Channel
import QuantumSwitch.Haar.Operator

/-!
# Differentiating a physical call in its output frame

Only the input at stage one and of the selected colour varies. The
matrix-unit derivative is a single simple tensor, with the external
frame vector and the emitted record carrying different colours.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k : ℕ}

/-- Pair a sum of simple tensors with a single simple tensor. -/
theorem simple_pair {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq I] (α : ℂ) (u : I → A → ℂ) (v : A → ℂ)
    (p : I → B → ℂ) (q : B → ℂ) (a : I) :
    (∑ b, ∑ x, conj (α * ∑ i, u i x * p i b) * (α * (v x * q b))) =
      conj α * α * ∑ i, overlap (u i) v * overlap (p i) q := by
  have he := tensor_pair α u (fun _ => v) p (fun j => if j = a then q else 0)
  have hz (z : B → ℂ) : overlap z 0 = 0 := by simp [overlap]
  simpa [ite_apply, mul_ite, apply_ite (overlap _), hz] using he

namespace Geometry

/-- A matrix-unit derivative, taking the frame column of colour d to c. -/
def slope (G : Geometry k) (V : Basis k) (c d : Bit) (r : Pair k) : Oracle k :=
  fun e => Matrix.of fun y u =>
    if u.1 = 1 ∧ d = u.2.1 then
      bell k * (out V c r.1 y * (left (B := Record k) (G.recVec d u.2.2 r.2) e))
    else 0

def vary (G : Geometry k) (V : Basis k) (c d : Bit) (P : CMatrix (Pair k))
    (l : Pair k) : Oracle k :=
  ∑ r, P r l • G.slope V c d r

theorem slope_entry [NeZero k] (G : Geometry k) (c d : Bit) (i j : Fin k)
    (e : Private k) (y u : Target k) :
    Haar.HasD (c,i) (d,j) (fun V : Basis k => G.kraus V e y u)
      (fun V => G.slope V c d (i,j) e y u)
      (fun V => G.slope V d c (j,i) e y u) := by
  by_cases hs : u.1 = 1
  · by_cases ht : y.1 = 2
    · simp [kraus, display, hs, out, ht, column, record, slope]
      have h := (Haar.HasD.sum Finset.univ (fun r _ =>
        (Haar.HasD.entry (c,i) (d,j) y.2 (u.2.1,r)).mul_const
          (left (G.recVec u.2.1 u.2.2 r) e))).const_mul (bell k)
      apply h.congr
      · intro V
        by_cases hd : d = u.2.1 <;> simp [hd, ite_mul]
      · intro V
        by_cases hc : c = u.2.1 <;> simp [hc, ite_mul]
    · simp [kraus, slope, display, hs, ht, out]
      exact Haar.HasD.const _ _ _
  · simp [kraus, slope, display, hs]
    exact Haar.HasD.const _ _ _

theorem regular [NeZero k] (G : Geometry k) (e : Private k) (y u : Target k) :
    Haar.Regular (fun V : Basis k => G.kraus V e y u) := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  exact ⟨_,_,G.slope_entry c d i j e y u⟩

/-- The two possible oriented metric arrays. -/
def face (G : Geometry k) (c d : Bit) : CMatrix (Pair k) :=
  Matrix.of fun u r => overlap (G.recVec c u.1 r.1) (G.recVec d u.2 r.2)

theorem face_forward (G : Geometry k) : G.face 0 1 = G.Z := by
  ext ⟨x,y⟩ ⟨i,j⟩
  exact G.rec_cross x y i j

theorem face_reverse (G : Geometry k) (u r : Pair k) :
    G.face 1 0 u r = conj (G.Z u.swap r.swap) := by
  rcases u with ⟨x,y⟩
  rcases r with ⟨i,j⟩
  change G.face 1 0 (x,y) (i,j) = conj (G.Z (y,x) (j,i))
  rw [← G.rec_cross]
  simp [face, overlap, mul_comm]

theorem slope_pair (G : Geometry k) (V : Basis k) (c d : Bit)
    (r : Pair k) (u v : Target k) :
    (∑ e, ∑ y, conj (G.kraus V e y u) * G.slope V c d r e y v) =
      if u.1 = 1 ∧ c = u.2.1 ∧ v.1 = 1 ∧ d = v.2.1 then
        (k : ℂ)⁻¹ * G.face c d (u.2.2,v.2.2) r else 0 := by
  by_cases hv : v.1 = 1 ∧ d = v.2.1
  · simp only [slope, hv, Matrix.of_apply, ite_true, and_true, kraus]
    rw [simple_pair (bell k) (display V u) (out V c r.1) (G.record u)
      (left (G.recVec v.2.1 v.2.2 r.2)) r.1, conj_bell, bell_sq]
    rcases u with ⟨s,a,x⟩
    fin_cases s <;> simp [display, record]
    by_cases h : c = a
    · subst a
      simp [face]
    · simp [h, Ne.symm h]
  · simp [slope, hv]

theorem horizontal (G : Geometry k) (V : Basis k) (c d : Bit)
    {P : CMatrix (Pair k)} (hp : G.face c d * P = 0) (l : Pair k) :
    ∑ e, (G.kraus V e)ᴴ * G.vary V c d P l e = 0 := by
  have he (u v : Target k) :
      ∑ r, P r l * (∑ e, ∑ y, conj (G.kraus V e y u) * G.slope V c d r e y v) = 0 := by
    simp only [slope_pair]
    split
    · have hz := congrArg (fun A => A (u.2.2,v.2.2) l) hp
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hz
      simpa [Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm] using
        congrArg ((k : ℂ)⁻¹ * ·) hz
    · simp
  ext u v
  have hv (e : Private k) : G.vary V c d P l e =
      ∑ r, P r l • G.slope V c d r e := by simp only [vary, Finset.sum_apply, Pi.smul_apply]
  simp only [hv, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl] using he u v

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
