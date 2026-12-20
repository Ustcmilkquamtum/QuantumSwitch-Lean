import Accuracy.Allocation.Test.Polarize

/-! # Normalization and transpose of the ideal cross response -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem emitted (C : Layout I T) (d : Color) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Letter I) (q : Pair I) :
    wave C d (switchOp (Physical.kraus C p Z (some x)) (direct C d)) q () =
      bellScale I * (L Z x (d,q) * (Real.sqrt (p/Fintype.card I) : ℂ)) := by
  simp [wave,direct_F,Physical.kraus,erased,emit_D,flag_inj]

theorem not_emitted (C : Layout I T) (d : Color) (p : ℝ) (Z : CMatrix (Pair I))
    (q : Pair I) :
    wave C d (switchOp (Physical.kraus C p Z none) (direct C d)) q () = 0 := by
  have hn : C.E d q.2 ≠ C.D d q.1 := by simp [Layout.E,Layout.D]
  simp [wave,direct_F,Physical.kraus,idle_D,hn]

theorem coefficient (I : Type) [Fintype I] (hp : 0 ≤ p) (u v : ℂ) :
    bellScale I * (u * (Real.sqrt (p/Fintype.card I) : ℂ)) *
        star (bellScale I * (v * (Real.sqrt (p/Fintype.card I) : ℂ))) =
    ((p:ℂ) / Fintype.card (Pair I)) * (star v * u) := by
  have hh : (Real.sqrt (p/Fintype.card I) : ℂ)^2 = (p:ℂ) / Fintype.card I := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ p / Fintype.card I by positivity)
  rw [star_mul',star_mul',bell_real,show star (↑(Real.sqrt (p/Fintype.card I)):ℂ) = ↑(Real.sqrt (p/Fintype.card I)) by simp]
  calc
    _ = bellScale I * bellScale I * (Real.sqrt (p/Fintype.card I) : ℂ)^2 * (star v * u) := by ring
    _ = _ := by
      rw [bell_square,hh,Fintype.card_prod,Nat.cast_mul]
      simp only [div_eq_mul_inv,_root_.mul_inv]
      ring

theorem ideal_formula (C : Layout I T) (hp : 0 ≤ p) (hΓ : (L Z)ᴴ * L Z = Γ Z) :
    withIdeal C p Z = ((p:ℂ) / Fintype.card (Pair I)) • Zᵀ := by
  ext u v
  have he : ∑ x, star (L Z x (0,v)) * L Z x (1,u) = Z v u := by
    change ((L Z)ᴴ * L Z) (0,v) (1,u) = _
    rw [hΓ]
    simp [Γ]
  simp only [withIdeal,Matrix.sum_apply,Fintype.sum_option,Matrix.mul_apply,
    Fintype.sum_unique,show (default:Unit) = () from rfl,Matrix.conjTranspose_apply,not_emitted,zero_mul,zero_add,emitted,
    coefficient I hp,← mul_sum,he,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]

end QuantumSwitch.Accuracy.Allocation.Test
