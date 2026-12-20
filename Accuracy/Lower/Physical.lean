import Accuracy.Lower.Dephase

/-!
# Exact ideal outputs on the tilted dephasing probes

Each query has a private orthogonal bit. A single scalar 1+|z|²
normalizes its Kraus list. Only the diagonal control blocks are needed
when one channel is tilted. With both untilted, the required cross-control
entries are retained as well.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Matrix QIT
open scoped ComplexConjugate ComplexOrder MatrixOrder

def density (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2
def visible (z : ℂ) (i u : Bit) : ℂ := if u = i then 1 else z

theorem density_pos (z : ℂ) : 0 < density z := by unfold density; positivity

@[simp] theorem density_zero : density 0 = 1 := by simp [density]

theorem tilt_trace (z : ℂ) (ρ : Op) :
    (MatrixMap.ofKraus (tilt z) ρ).trace = (density z : ℂ) * ρ.trace := by
  have hm : (density z : ℂ) = 1 + conj z * z := by
    rw [density, Complex.ofReal_add, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
  rw [hm]
  simp [MatrixMap.ofKraus, tilt, trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem tilt_cp (z : ℂ) : MatrixMap.IsCompletelyPositive
    ((density z : ℂ)⁻¹ • MatrixMap.ofKraus (tilt z)) := by
  let F := MatrixMap.ofKraus (tilt z)
  have he : MatrixMap.choi ((density z : ℂ)⁻¹ • F) =
      (density z : ℂ)⁻¹ • MatrixMap.choi F := rfl
  rw [MatrixMap.IsCompletelyPositive, he]
  have h : 0 ≤ (density z : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast (inv_pos.mpr (density_pos z)).le
  exact Matrix.PosSemidef.smul (MatrixMap.ofKraus_completelyPositive _) h

def tilted (z : ℂ) : Channel Bit Bit where
  map := (density z : ℂ)⁻¹ • MatrixMap.ofKraus (tilt z)
  completelyPositive := tilt_cp z
  tracePreserving := by
    intro ρ
    have h : (density z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (density_pos z).ne'
    rw [LinearMap.smul_apply, Matrix.trace_smul, tilt_trace, smul_eq_mul, inv_mul_cancel_left₀ h]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (tilt_cp z)

theorem tilt_scale (z : ℂ) :
    MatrixMap.ofKraus (tilt z) = (density z : ℂ) • (tilted z).map := by
  have h : (density z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (density_pos z).ne'
  change _ = (density z : ℂ) • (density z : ℂ)⁻¹ • _
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem ground_map : (tilted 0).map = MatrixMap.ofKraus plain := by
  have h := tilt_scale 0
  simpa [plain] using h.symm

theorem ground_basis (i : Bit) :
    (tilted 0).map (Matrix.single i i 1) = Matrix.single i i 1 := by
  rw [ground_map]
  change dephase _ = _
  ext u v
  rw [dephase_apply]
  by_cases h : u = v
  · simp [h]
  · simp [h, Matrix.single_apply]; grind

theorem tilted_basis (z : ℂ) (i u v : Bit) :
    (tilted z).map (Matrix.single i i 1) u v =
      (density z : ℂ)⁻¹ * (conj (visible z i v) * visible z i u) := by
  change ((density z : ℂ)⁻¹ • MatrixMap.ofKraus (tilt z)) _ _ _ = _
  rw [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, ← cross_self, cross_single]
  fin_cases i <;> simp [tilt, visible]

/-- The tilted channel is last in the desired order p. -/
def ideal (p : Bit) (z : ℂ) : Channel CT CT :=
  if p = 0 then qSwitch (tilted 0) (tilted z) else qSwitch (tilted z) (tilted 0)

theorem ideal_pp (p i u v : Bit) (z : ℂ) :
    (ideal p z).map (Matrix.single (p,i) (p,i) 1) (p,u) (p,v) =
      (density z : ℂ)⁻¹ * (conj (visible z i v) * visible z i u) := by
  have hh (b : Bit) :
      controlBlock (Matrix.single (b,i) (b,i) 1) b b = Matrix.single i i 1 := by
    ext a d; simp [controlBlock, Matrix.single_apply]
  change controlBlock ((ideal p z).map (Matrix.single (p,i) (p,i) 1)) p p u v = _
  fin_cases p
  · change controlBlock ((qSwitch (tilted 0) (tilted z)).map
      (Matrix.single (0,i) (0,i) 1)) 0 0 u v = _
    rw [qSwitch_block_zero, hh, ground_basis, tilted_basis]
  · change controlBlock ((qSwitch (tilted z) (tilted 0)).map
      (Matrix.single (1,i) (1,i) 1)) 1 1 u v = _
    rw [qSwitch_block_one, hh, ground_basis, tilted_basis]

theorem switch_plain (r s p i f u : Bit) :
    switchOp (plain r) (plain s) (f,u) (p,i) =
      if r = i ∧ s = i ∧ f = p ∧ u = i then 1 else 0 := by
  simp [switchOp_apply, plain, tilt, Matrix.mul_apply, ite_and]
  split_ifs <;> grind

theorem ideal_ground (p q i : Bit) :
    (qSwitch (tilted 0) (tilted 0)).map (Matrix.single (p,i) (q,i) 1) =
      Matrix.single (p,i) (q,i) 1 := by
  rw [qSwitch_map_eq_ofKraus _ _ ground_map ground_map]
  ext ⟨f,u⟩ ⟨g,v⟩
  rw [← cross_self, cross_single]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, switch_plain]
  fin_cases i <;> simp [Matrix.single_apply] <;> split_ifs <;> grind

end QuantumSwitch.Accuracy.Lower
