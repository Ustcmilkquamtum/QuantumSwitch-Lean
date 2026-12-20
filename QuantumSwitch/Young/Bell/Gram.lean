import QuantumSwitch.Young.Bell.Assembly

/-! # Gram action on the last vacancy and its orbit -/

open QIT Matrix Equiv Finset
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem arm_overlap (r : Fin (n+1)) (hr : r ≠ Fin.last n) :
    (arm T n r)ᴴ * lastPort T n =
      (Fintype.card T : ℂ)⁻¹ • (1 : CMatrix (Words n T)) := by
  induction r using Fin.lastCases with
  | last => contradiction
  | cast i =>
    rw [arm,conjTranspose_mul,onPorts_unitary T (n+1),shift,swap_comm]
    exact lastPort_swap i

theorem X_on_embed :
    X (action T n) (Fin.last n) * embed (Words n T) (Fin.last n) =
      ∑ r ∈ Iio (Fin.last n), embed (Words n T) r := by
  rw [X, Matrix.sum_mul]
  exact sum_congr rfl fun r _ => induced_shift _ r

omit [Fintype T] in
theorem sum_embed_apply (s : Finset (Fin (n+1))) (r : Fin (n+1))
    (x y : Words n T) :
    (∑ i ∈ s, embed (Words n T) i) (r,x) y =
      if r ∈ s then (1 : CMatrix (Words n T)) x y else 0 := by
  rw [Matrix.sum_apply]
  simp [embed,ite_and,Matrix.one_apply]

theorem gram_last [Nonempty T] :
    gram T n * embed (Words n T) (Fin.last n) =
      (1 + (Fintype.card T : ℂ)⁻¹ • X (action T n) (Fin.last n)) *
        embed (Words n T) (Fin.last n) := by
  rw [gram,Matrix.mul_assoc,assembly_embed,arm_last,Matrix.add_mul,Matrix.one_mul,
    Matrix.smul_mul,X_on_embed]
  ext ⟨r,x⟩ y
  change ((arm T n r)ᴴ * lastPort T n) x y = _
  rw [Matrix.add_apply,Matrix.smul_apply,sum_embed_apply]
  simp only [mem_Iio]
  by_cases he : r = Fin.last n
  · subst r
    rw [arm_last,lastPort_gram]
    simp [embed,Matrix.one_apply]
  have hl := lt_of_le_of_ne (Fin.le_last r) he
  rw [arm_overlap r he,Matrix.smul_apply,ite_eq_left hl]
  simp [embed,he]

/-- Extend equations between equivariant maps from one summand. -/
theorem extend_last {A B : CMatrix (Domain T n)}
    (ha : ∀ g, Commute A (action T n g)) (hb : ∀ g, Commute B (action T n g))
    (he : A * embed (Words n T) (Fin.last n) = B * embed (Words n T) (Fin.last n)) :
    A = B := by
  apply ext_embed
  intro r
  rw [← induced_shift (wires T n) r, ← Matrix.mul_assoc, (ha _).eq,Matrix.mul_assoc,he,
    ← Matrix.mul_assoc, ← (hb _).eq,Matrix.mul_assoc]

end QuantumSwitch.Young.Bell
