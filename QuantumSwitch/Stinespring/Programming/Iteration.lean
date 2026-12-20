import QuantumSwitch.Stinespring.Programming.Residual

/-!
# A finite processor using a fresh sample at each step

The recursive circuit has only known gates. The product-program identity
and the error bound are proved separately so the ideal state is never
supplied as an extra oracle to the circuit.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- Move the first sample next to the working system. -/
theorem reassociate_product (X Y : CMatrix H) (Z : CMatrix K) :
    (Channel.reindex (Equiv.prodAssoc H H K).symm).map
      (Matrix.kronecker X (Matrix.kronecker Y Z)) =
        Matrix.kronecker (Matrix.kronecker X Y) Z := by
  rw [reindex_map]
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨r,s⟩,t⟩
  exact (mul_assoc (X i r) (Y j s) (Z k t)).symm

/-- Consume an ordered block of L programs. -/
def series (H : Type) [Fintype H] [DecidableEq H] (h : ℝ) :
    (L : ℕ) → Channel (H × TensorPower H L) H
  | 0 => Channel.reindex (Equiv.prodPUnit H)
  | n+1 => (series H h n).comp
      (((processor H h).prod (Channel.idChannel (TensorPower H n))).comp
        (Channel.reindex (Equiv.prodAssoc H H (TensorPower H n)).symm))

/-- A serial application of a channel, with the initial call on the right. -/
def sequential (Φ : Channel H H) : ℕ → Channel H H
  | 0 => Channel.idChannel H
  | n+1 => (sequential Φ n).comp Φ

theorem series_product_map (σ : State H) (h : ℝ) (L : ℕ) (X : CMatrix H) :
    (series H h L).map (Matrix.kronecker X (σ.tensorPower L).matrix) =
      (sequential (step σ h) L).map X := by
  induction L generalizing X with
  | zero =>
    change (Channel.reindex (Equiv.prodPUnit H)).map
      (Matrix.kronecker X State.unit.matrix) = (Channel.idChannel H).map X
    rw [reindex_map, idChannel_map]
    ext i j
    change X i j * 1 = X i j
    rw [mul_one]
  | succ n ih =>
    change ((series H h n).comp
      (((processor H h).prod (Channel.idChannel (TensorPower H n))).comp
        (Channel.reindex (Equiv.prodAssoc H H (TensorPower H n)).symm))).map
      (Matrix.kronecker X (Matrix.kronecker σ.matrix (σ.tensorPower n).matrix)) =
      ((sequential (step σ h) n).comp (step σ h)).map X
    rw [Wires.comp_map, Wires.comp_map, reassociate_product, prod_id_map, ih,
      Wires.comp_map, step, Program.decode_map]

theorem series_product (σ : State H) (h : ℝ) (L : ℕ) :
    Program.decode (series H h L) (σ.tensorPower L) = sequential (step σ h) L := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Program.decode_map, series_product_map]

/-- The L-step hybrid estimate with an arbitrary external reference. -/
theorem sequential_error (σ : State H) {P : CMatrix H} (hp : IsStarProjection P)
    {a h : ℝ} (hσ : σ.matrix = (a : ℂ) • P)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) (L : ℕ) :
    CompleteBound (sequential (step σ h) L) (ideal P hp (L * (h*a))) (L * (2 * h^2)) := by
  induction L with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sequential, ideal_zero]
    exact CompleteBound.refl _
  | succ n ih =>
    rw [sequential, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul,
      ← ideal_add, add_comm ((n : ℝ) * (2 * h^2))]
    exact ih.comp (step_error σ hp hσ ha ha' hh)

/-- A complete reflection from L samples of the maximally mixed state on
a d-dimensional projection. -/
theorem series_error (σ : State H) {P : CMatrix H} (hp : IsStarProjection P)
    {d : ℝ} (hσ : σ.matrix = ((d⁻¹ : ℝ) : ℂ) • P) (hd : 1 ≤ d) {L : ℕ} (hL : 0 < L) :
    CompleteBound (Program.decode (series H (angle d L) L) (σ.tensorPower L))
      (ideal P hp π) (2 * π^2 * d^2 / L) := by
  have hd' : 0 < d := by linarith
  have h := sequential_error σ hp hσ (inv_nonneg.mpr hd'.le) (inv_le_one_of_one_le₀ hd)
    (angle_nonneg hd'.le L) L
  rw [total_angle hd' hL, reflection_error hL, ← series_product] at h
  exact h

end

end QuantumSwitch.DME
