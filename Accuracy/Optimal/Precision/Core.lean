import Accuracy.Optimal.Precision.Visible

/-!
# Isometries on the input code before the link rotation

At stage zero the unsummed input coordinate is Y. At stage one it
is X. A uses its private rotation and metric in both cases. B uses
the unrotated pair and an orthogonal star branch at stage one.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

abbrev Payload (k K : ℕ) := Code k K → Fin k → Record k → ℂ
abbrev Dark (k K : ℕ) := Record k → Matrix (Port k K) (Code k K) ℂ

def xy (r : Bit) (x i : Fin k) : Pair k := if r = 0 then (i,x) else (x,i)

@[simp] theorem xy_inj (r : Bit) (x y i : Fin k) :
    xy r x i = xy r y i ↔ x = y := by
  fin_cases r <;> simp [xy]

def payloadA (G : Geometry k) (O : Angles k K) : Payload k K :=
  fun u i => rotated G (O (angle u.1 u.2.2.1)) u.2.2.1 (xy u.2.1 u.2.2.2 i)

def payloadB (k K : ℕ) : Payload k K :=
  fun u i => ket (u.2.2.1,xy u.2.1 u.2.2.2 i)

def Normal (P : Payload k K) : Prop :=
  ∀ (a : Tag K) (r c : Bit) (x y i : Fin k),
    overlap (P (a,r,c,x) i) (P (a,r,c,y) i) = if x = y then 1 else 0

theorem normal_A (G : Geometry k) (O : Angles k K) : Normal (payloadA G O) := by
  intro a r c x y i
  simp only [payloadA, rotated_same, xy_inj]

theorem normal_B (k K : ℕ) : Normal (payloadB k K) := by
  intro a r c x y i
  simp [payloadB]

def emission (T : Links k K) (V : Basis k) (s : Fin 4) (P : Payload k K) : Dark k K :=
  fun e => Matrix.of fun y u => bell k * ∑ i, screen T V s u i y * P u i e

theorem emission_pair (T : Links k K) (V : Basis k) (s : Fin 4) (P Q : Payload k K)
    (u v : Code k K) :
    (∑ e, ∑ y, conj (emission T V s P e y u) * emission T V s Q e y v) =
      (k : ℂ)⁻¹ * ∑ i, ∑ j, overlap (screen T V s u i) (screen T V s v j) *
        overlap (P u i) (Q v j) := by
  simp only [emission, Matrix.of_apply, tensor_pair, conj_bell, bell_sq]

theorem emission_orthogonal [NeZero k] (T : Links k K) (V : Basis k) {s : Fin 4}
    (hs : s ≠ 1) {P : Payload k K} (hP : Normal P) (u v : Code k K) :
    (∑ e, ∑ y, conj (emission T V s P e y u) * emission T V s P e y v) =
      if u = v then 1 else 0 := by
  rcases u with ⟨a,r,c,x⟩
  rcases v with ⟨b,t,d,y⟩
  rw [emission_pair]
  simp only [screen_pair T V s hs, Prod.mk.injEq]
  by_cases ha : a = b
  · subst b
    by_cases hr : r = t
    · subst t
      by_cases hc : c = d
      · subst d
        by_cases hx : x = y <;> simp [ite_mul, hP a r c, hx, NeZero.ne k]
      · simp [hc]
    · simp [hr]
  · simp [ha]

def darkA (G : Geometry k) (O : Angles k K) (V : Basis k) : Dark k K :=
  emission (fun _ => 1) V 0 (payloadA G O)

def darkB (F : Frames k K) : Dark k K :=
  emission F.T F.VB 2 (payloadB k K)

def coeff (r : Bit) : ℂ := if r = 0 then 1 else bell 2

def coreA (G : Geometry k) (O : Angles k K) (V : Basis k) : Active k K :=
  Sum.elim (darkA G O V) (fun _ => 0)

def coreB (F : Frames k K) : Active k K :=
  Sum.elim
    (fun e => Matrix.of fun y u => coeff u.2.1 * darkB F e y u)
    (fun _ => Matrix.of fun y u => bell 2 * bright F u y)

theorem coreA_pair [NeZero k] (G : Geometry k) (O : Angles k K) (V : Basis k)
    (u v : Code k K) :
    (∑ e, ∑ y, conj (coreA G O V e y u) * coreA G O V e y v) =
      if u = v then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  simpa [coreA, darkA] using
    emission_orthogonal (fun _ => 1) V (s := 0) (by decide) (normal_A G O) u v

theorem coreB_pair_split (F : Frames k K) (u v : Code k K) :
    (∑ e, ∑ y, conj (coreB F e y u) * coreB F e y v) =
      conj (coeff u.2.1) * coeff v.2.1 *
        (∑ e, ∑ y, conj (darkB F e y u) * darkB F e y v) +
      (bell 2 * bell 2) * overlap (bright F u) (bright F v) := by
  rw [Fintype.sum_sum_type]
  simp only [coreB, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, map_mul, conj_bell,
    Fintype.sum_unique, overlap, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem coreB_pair [NeZero k] (F : Frames k K) (u v : Code k K) :
    (∑ e, ∑ y, conj (coreB F e y u) * coreB F e y v) =
      if u = v then 1 else 0 := by
  rw [coreB_pair_split, darkB,
    emission_orthogonal F.T F.VB (s := 2) (by decide) (normal_B k K) u v, bright_pair]
  by_cases h : u = v
  · subst v
    rcases u with ⟨a,r,c,x⟩
    fin_cases r <;> norm_num [coeff, bell_sq]
  · simp [h]

theorem coreA_isometry [NeZero k] (G : Geometry k) (O : Angles k K) (V : Basis k) :
    ∑ e, (coreA G O V e)ᴴ * coreA G O V e = 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, coreA_pair, Matrix.one_apply]

theorem coreB_isometry [NeZero k] (F : Frames k K) :
    ∑ e, (coreB F e)ᴴ * coreB F e = 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, coreB_pair, Matrix.one_apply]

end QuantumSwitch.Accuracy.Optimal.Precision
