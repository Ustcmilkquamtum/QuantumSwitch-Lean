import Accuracy.TwoSidedCorrection.Taylor

/-!
# From two insertions to the compressed exponential bound

We use exactly three instances of the two-insertion estimate (89) before
the rotation. The middle operators are I, P, and P². Here P may denote
the estimate from (105), so the proof does not simplify P² to P.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [DecidableEq β] in
theorem opNorm_product {A : Matrix β α ℂ} {B : Matrix α γ ℂ} {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (l2_opNorm_mul _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

omit [DecidableEq β] in
theorem opNorm_difference {X Y : Matrix β α ℂ} {a b : ℝ}
    (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) :
    ‖X - Y‖ ≤ a + b :=
  (norm_sub_le _ _).trans (add_le_add hx hy)

/-- Uniform bound on the full generator, without compression. -/
theorem rotation_generator_bound {H P : Matrix α α ℂ} (hh : ‖H‖ ≤ 4) (hp : ‖P‖ ≤ 2) :
    ‖generator H P + secondGenerator H P‖ ≤ 144 := by
  have hG := opNorm_difference (opNorm_product hh hp) (opNorm_product hp hh)
  have hD := opNorm_difference (opNorm_product (opNorm_product (opNorm_product hp hh) hp) hh)
    (opNorm_product (opNorm_product (opNorm_product hh hp) hh) hp)
  exact ((norm_add_le _ _).trans (add_le_add hG hD)).trans (by norm_num)

theorem rotation_apply_bound {H P : Matrix α α ℂ} (hh : ‖H‖ ≤ 4) (hp : ‖P‖ ≤ 2)
    {Z : Matrix α γ ℂ} {w : ℝ} (h : ‖H * Z‖ ≤ w) (h' : ‖H * (P * Z)‖ ≤ w) :
    ‖(generator H P + secondGenerator H P) * Z‖ ≤ 27 * w := by
  simp only [generator, secondGenerator, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have hg := opNorm_difference h' (opNorm_product hp h)
  have hd := opNorm_difference (opNorm_product hp (opNorm_product hh (opNorm_product hp h)))
    (opNorm_product hh (opNorm_product hp h'))
  exact ((norm_add_le _ _).trans (add_le_add hg hd)).trans (le_of_eq (by ring))

structure InsertionBounds (H P : Matrix α α ℂ) (J : Matrix α β ℂ) (u w : ℝ) : Prop where
  one : ‖H * J‖ ≤ u
  two : ‖H * (H * J)‖ ≤ w
  twice : ‖H * (P * (H * J))‖ ≤ w
  squared : ‖H * (P * (P * (H * J)))‖ ≤ w

/-- The compressed generator bounds needed by the cubic remainder
are consequences of the one- and two-insertion bounds alone. -/
theorem rotation_edges {H P : Matrix α α ℂ} {p : Matrix β β ℂ}
    {J : Matrix α β ℂ} {V : Matrix β γ ℂ} {Y : Matrix α γ ℂ}
    {u w : ℝ} (hh : ‖H‖ ≤ 4) (hp : ‖P‖ ≤ 2) (hp' : ‖p‖ ≤ 2)
    (hhH : Hᴴ = H) (hpH : Pᴴ = P) (hint : P * J = J * p)
    (hv : ‖V‖ ≤ 1) (hb : InsertionBounds H P J u w)
    (hy : ‖Y‖ ≤ 2 * u) (hyh : ‖H * Y‖ ≤ w) (hyp : ‖H * (P * Y)‖ ≤ w) :
    EdgeBounds (generator H P) (secondGenerator H P) Jᴴ (Jᴴ * H) (J * V) Y
      (4 * u) (81 * w) := by
  let G := generator H P
  let D := secondGenerator H P
  let A := G + D
  have hu := (norm_nonneg _).trans hb.one
  have hw := (norm_nonneg _).trans hb.two
  have hga : Gᴴ = -G := generator_antihermitian H P hhH hpH
  have hda : Dᴴ = -D := secondGenerator_antihermitian H P hhH hpH
  have haa : Aᴴ = -A := by rw [show A = G + D by rfl, conjTranspose_add, hga, hda, neg_add]
  have hgj : G * J = H * J * p - P * (H * J) := by
    rw [show G = H * P - P * H by rfl, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc P, hint, ← Matrix.mul_assoc]
  have hg : ‖G * J‖ ≤ 4 * u := by
    rw [hgj]
    exact (opNorm_difference (opNorm_product hb.one hp') (opNorm_product hp hb.one)).trans
      (le_of_eq (by ring))
  have hd : ‖D * J‖ ≤ 4 * w := by
    simp only [D, secondGenerator, Matrix.sub_mul, Matrix.mul_assoc, hint]
    have h := opNorm_difference (opNorm_product hp hb.twice) (opNorm_product hb.twice hp')
    simpa only [Matrix.mul_assoc] using h.trans (le_of_eq (show 2 * w + w * 2 = 4 * w by ring))
  have hag : ‖A * (G * J)‖ ≤ 81 * w := by
    have hb1 : ‖H * (G * J)‖ ≤ 3 * w := by
      rw [hgj, Matrix.mul_sub, ← Matrix.mul_assoc H (H * J) p]
      exact (opNorm_difference (opNorm_product hb.two hp') hb.twice).trans (le_of_eq (by ring))
    have hb2 : ‖H * (P * (G * J))‖ ≤ 3 * w := by
      rw [hgj, Matrix.mul_sub P, Matrix.mul_sub, ← Matrix.mul_assoc P (H * J) p,
        ← Matrix.mul_assoc H _ p]
      exact (opNorm_difference (opNorm_product hb.twice hp') hb.squared).trans (le_of_eq (by ring))
    exact (rotation_apply_bound hh hp hb1 hb2).trans (le_of_eq (by ring))
  constructor
  · rw [← l2_opNorm_conjTranspose, conjTranspose_mul, hhH, conjTranspose_conjTranspose]
    exact hb.one.trans (by linarith)
  · exact hy.trans (by linarith)
  · change ‖Jᴴ * G‖ ≤ _
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, hga, conjTranspose_conjTranspose,
      Matrix.neg_mul, norm_neg]
    exact hg
  · rw [← Matrix.mul_assoc]
    exact (right_contraction hv _).trans hg
  · change ‖Jᴴ * D‖ ≤ _
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, hda, conjTranspose_conjTranspose,
      Matrix.neg_mul, norm_neg]
    exact hd.trans (by linarith)
  · rw [← Matrix.mul_assoc]
    exact (right_contraction hv _).trans (hd.trans (by linarith))
  · change ‖Jᴴ * H * A‖ ≤ _
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, haa, conjTranspose_mul, hhH,
      conjTranspose_conjTranspose, Matrix.neg_mul, norm_neg]
    exact (rotation_apply_bound hh hp hb.two hb.twice).trans (by linarith)
  · exact (rotation_apply_bound hh hp hyh hyp).trans (by linarith)
  · change ‖A * (G * (J * V))‖ ≤ _
    rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc]
    exact (right_contraction hv _).trans hag

end

end QuantumSwitch.Accuracy.TwoSided
