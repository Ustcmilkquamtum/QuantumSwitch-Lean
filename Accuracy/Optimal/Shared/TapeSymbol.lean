import Accuracy.Optimal.Shared.TapeSite
import Accuracy.Optimal.Moments.Shear

/-! # First-row interpolation for an arbitrary off-diagonal symbol on the tape -/

open Matrix QIT
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Lower.Frame Moments ColumnSite

variable {k q : ℕ}

theorem factor_mark (c e : Bit) (v : Fin k → ℂ) (Z : CMatrix (Fin k)) (x : Fin k) :
    ∑ i, ∑ j, Z i j • Moments.mark c e x v i j = factor (changeX x v) (off c e Z) := by
  ext u w
  rcases u with _ | ⟨b,y,a⟩ <;> rcases w with _ | ⟨d,t,r⟩
  · simp [Matrix.sum_apply,Moments.mark,factor]
  · simp [Matrix.sum_apply,Moments.mark,factor]
  · simp [Matrix.sum_apply,Moments.mark,factor]
  · by_cases hb : b = c <;> by_cases hd : d = e <;> by_cases hy : y = x <;>
      simp [Moments.mark,Matrix.sum_apply,Matrix.single_apply,factor,changeX,off_entry,
        hb,hd,hy,eq_comm (a:=c) (b:=b),eq_comm (a:=e) (b:=d),
        eq_comm (a:=x) (b:=y),ite_and,mul_ite,Finset.sum_ite_irrel,mul_comm]

theorem collective_sum {I T : Type} [Fintype I] [DecidableEq T] (n : ℕ) (A : I → CMatrix T) :
    ∑ i, collectiveOp n (A i) = collectiveOp n (∑ i, A i) := by
  ext p z
  simp only [collectiveOp,Matrix.sum_apply,atSite_entry,Finset.sum_mul]
  exact Finset.sum_comm

theorem collective_scale {T : Type} [DecidableEq T] (n : ℕ) (c : ℂ) (A : CMatrix T) :
    c • collectiveOp n A = collectiveOp n (c • A) := by
  ext p z
  simp [collectiveOp,Matrix.sum_apply,atSite_entry,Finset.mul_sum]

theorem symbol_band (q : ℕ) (c e : Bit) (v : Fin k → ℂ) (Z : CMatrix (Fin k)) (x : Fin k) :
    symbol q c e v Z x = band fun s : Mask q => moveSum s.card v (off c e Z) x := by
  simp only [symbol,collective_scale,collective_sum,factor_mark,factor_band,moveSum]

def trim (k q h : ℕ) : CMatrix (Tape k q) :=
  band fun s : Mask q => cap (Fin k) (Data k) s.card h

theorem trim_adjoint (k q h : ℕ) : (trim k q h)ᴴ = trim k q h := by
  simp only [trim,band_adjoint,cap_adjoint]

theorem trim_square (k q h : ℕ) : trim k q h * trim k q h = trim k q h := by
  simp only [trim,band_mul,cap_square]

theorem trim_slice (h : ℕ) (s : Mask q) (ξ : Tape k q → ℂ) :
    cap (Fin k) (Data k) s.card h *ᵥ slice s (trim k q h *ᵥ ξ) =
      slice s (trim k q h *ᵥ ξ) := by
  rw [trim,slice_band,Matrix.mulVec_mulVec,cap_square]

theorem trim_interp [NeZero k] {h : ℕ} {B : ℝ}
    (hb : (k:ℝ) + h + k ≤ B*k*load q k) : Interpolates (trim k q h) B := by
  intro c e hce v hv Z m hm r hr ξ
  have hd : 0 ≤ B*k*load q k := le_trans (by positivity) hb
  have hd' : ‖off c e Z‖^2 * (Fintype.card (Fin k) + (h:ℝ) + m) ≤
      B*k*load q k*‖Z‖^2 := by
    rw [Fintype.card_fin,mul_comm]
    exact mul_le_mul ((add_le_add_right (show (m:ℝ) ≤ k by exact_mod_cast hm) _).trans hb)
      (pow_le_pow_left₀ (norm_nonneg _) (off_norm c e Z) _) (sq_nonneg _) hd
  have he : symbol q c e v Z =
      fun i => band (fun s : Mask q => moveSum s.card v (off c e Z) i) :=
    funext (symbol_band q c e v Z)
  rw [he,mass_slices,mass_slices,weight_slices,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    interp hv (off_sq c e hce Z) hr (mul_nonneg hd (sq_nonneg _)) hd' _ (trim_slice h s ξ)

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
