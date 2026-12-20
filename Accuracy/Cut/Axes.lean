import Accuracy.Cut.Effect
import QuantumSwitch.Channels.Switch

/-!
# Ideal switch with a corrected unitary query

The two ordered, corrected experiments have the same target Kraus
operator. Both assignments of the physical control values are allowed.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

structure Axes (X T : Type) [Fintype X] [Fintype T] [DecidableEq X] [DecidableEq T] where
  F : Matrix X T ℂ
  G : Matrix X T ℂ
  left : Fᴴ * F = 1
  right : Gᴴ * G = 1
  cross : Fᴴ * G = 0
  cover : F * Fᴴ + G * Gᴴ = 1

variable {T X Y : Type} [Fintype X] [Fintype T] [Fintype Y]
  [DecidableEq T] [DecidableEq X] [DecidableEq Y]

def half : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem half_square : half * half = (2:ℂ)⁻¹ := by
  rw [half, ← _root_.mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num),
    Complex.ofReal_ofNat]

theorem half_star : star half = half := by simp [half]

theorem unitary_left (U : Matrix.unitaryGroup T ℂ) : U.valᴴ * U.val = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

theorem unitary_right (U : Matrix.unitaryGroup T ℂ) : U.val * U.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

namespace Axes

theorem reverse (E : Axes X T) : E.Gᴴ * E.F = 0 := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose E.cross

def plus (E : Axes X T) := half • (E.F + E.G)

def minus (E : Axes X T) := half • (E.F - E.G)

omit [Fintype T] in
theorem two_halves : (2:ℂ)⁻¹ • ((1 : CMatrix T) + 1) = (1 : CMatrix T) := by
  rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem plus_iso (E : Axes X T) : E.plusᴴ * E.plus = 1 := by
  rw [plus, Matrix.conjTranspose_smul, half_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    half_square, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    E.left,E.cross,E.reverse,E.right,add_zero,zero_add,two_halves]

theorem minus_iso (E : Axes X T) : E.minusᴴ * E.minus = 1 := by
  rw [minus, Matrix.conjTranspose_smul, half_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    half_square, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    E.left,E.cross,E.reverse,E.right,sub_zero,zero_sub,sub_neg_eq_add,two_halves]

def rotate (E : Axes X T) (U V : Matrix.unitaryGroup T ℂ) : Axes X T where
  F := E.F * U.val
  G := E.G * V.val
  left := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.Fᴴ, E.left,
      Matrix.one_mul, unitary_left U]
  right := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.Gᴴ, E.right,
      Matrix.one_mul, unitary_left V]
  cross := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E.Fᴴ, E.cross,
      Matrix.zero_mul, Matrix.mul_zero]
  cover := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc E.F,
      Matrix.mul_assoc E.G, ← Matrix.mul_assoc U.val, ← Matrix.mul_assoc V.val,
      unitary_right U, unitary_right V,
      Matrix.one_mul, Matrix.one_mul, E.cover]

end Axes

def inject (T : Type) [DecidableEq T] (c : Fin 2) : Matrix (Fin 2 × T) T ℂ :=
  Matrix.of fun ix y => if ix = (c,y) then 1 else 0

theorem inject_iso (T : Type) [Fintype T] [DecidableEq T] (c : Fin 2) :
    (inject T c)ᴴ * inject T c = 1 := by
  ext x y
  simp [inject, Matrix.mul_apply, Matrix.one_apply, eq_comm]

def axes (T : Type) [Fintype T] [DecidableEq T] {s t : Fin 2}
    (h : s ≠ t) : Axes (Fin 2 × T) T where
  F := inject T s
  G := inject T t
  left := inject_iso T s
  right := inject_iso T t
  cross := by ext; simp [inject, Matrix.mul_apply,h.symm]
  cover := by
    ext ⟨i,x⟩ ⟨j,y⟩
    have he : ∀ b : Fin 2, b = s ∨ b = t := by
      intro b
      fin_cases s <;> fin_cases t <;> fin_cases b <;> simp_all
    rcases he i with rfl | rfl <;> rcases he j with rfl | rfl <;>
      simp [inject, Matrix.mul_apply, Matrix.one_apply, h,h.symm,eq_comm]

theorem switch_inject (A B : CMatrix T) (s : Fin 2) :
    switchOp A B * inject T s = inject T s * orderedOp A B s := by
  ext ⟨i,x⟩ y
  by_cases hi : i = s
  · subst i
    by_cases h : s = 0 <;> simp [Matrix.mul_apply, inject, orderedOp, mul_ite, ite_mul,h]
  · simp [Matrix.mul_apply, inject, hi, mul_ite]

/-- E and D are input and output axes. Each ideal Kraus amplitude
intertwines both axes by the same target matrix. -/
def Aligned (E : Axes X T) (D : Axes Y T) (Φ : Channel X Y) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, ∃ F : J → Matrix Y X ℂ, Φ.map = MatrixMap.ofKraus F ∧
    ∀ j, ∃ W : CMatrix T, F j * E.F = D.F * W ∧ F j * E.G = D.G * W

def directed (s : Fin 2) (A B : Channel T T) : Channel (Fin 2 × T) (Fin 2 × T) :=
  if s = 0 then qSwitch A B else qSwitch B A

def sender {s t : Fin 2} (h : s ≠ t) (U : Matrix.unitaryGroup T ℂ) :=
  (axes T h).rotate 1 (star U)

def receiver {s t : Fin 2} (h : s ≠ t) (U : Matrix.unitaryGroup T ℂ) :=
  (axes T h).rotate U 1

theorem aligned {s t : Fin 2} (h : s ≠ t) (A B : Channel T T)
    (U : Matrix.unitaryGroup T ℂ) (hb : B.map = Circuit.ad U.val) :
    Aligned (sender h U) (receiver h U) (directed s A B) := by
  obtain ⟨K,hk⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  have hB : B.map = MatrixMap.ofKraus (fun _ : Unit => U.val) := hb
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by rw [← hs]; exact h.symm
    rw [directed, ite_eq_left hs]
    refine ⟨_,_,_,qSwitch_map_eq_ofKraus A B hk hB, fun j => ⟨K j.1,?_,?_⟩⟩
    · change switchOp _ _ * (inject T s * 1) = (inject T s * U.val) * _
      rw [Matrix.mul_one, switch_inject, orderedOp, ite_eq_left hs, Matrix.mul_assoc]
    · change switchOp _ _ * (inject T t * U.valᴴ) = (inject T t * 1) * _
      rw [Matrix.mul_one, ← Matrix.mul_assoc, switch_inject, orderedOp, ite_eq_right ht,
        Matrix.mul_assoc, Matrix.mul_assoc, unitary_right U,
        Matrix.mul_one]
  · have ht : t = 0 := by omega
    rw [directed, ite_eq_right hs]
    refine ⟨_,_,_,qSwitch_map_eq_ofKraus B A hB hk, fun j => ⟨K j.2,?_,?_⟩⟩
    · change switchOp _ _ * (inject T s * 1) = (inject T s * U.val) * _
      rw [Matrix.mul_one, switch_inject, orderedOp, ite_eq_right hs, Matrix.mul_assoc]
    · change switchOp _ _ * (inject T t * U.valᴴ) = (inject T t * 1) * _
      rw [Matrix.mul_one, ← Matrix.mul_assoc, switch_inject, orderedOp, ite_eq_left ht,
        Matrix.mul_assoc, Matrix.mul_assoc, unitary_right U,
        Matrix.mul_one]

end QuantumSwitch.Accuracy.Cut
