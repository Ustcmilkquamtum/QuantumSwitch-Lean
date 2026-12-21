import Accuracy.Optimal.Moments.Extra.Cost
import Accuracy.Optimal.Moments.Initialize

/-!
# The off-diagonal operator-norm moment in Lemma S5.12

The measured vector f(x) is `observed ξ x`. The entry (i,j) of
`outcome c e false x` is K[(e,j),(c,i)]. Throughout the estimate
the integration uses the original Gaussian probability measure.
The same coefficient realization covers both group orientations,
the transpose and every order 1 ≤ m ≤ k.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {k n q m : ℕ} [NeZero k] {c e : Bit} {X : Register} {L : Layers}
  {A r : ℝ} {ξ : Packed L k n X}

def symbolRate (A : ℝ) := 64 * Real.sqrt A * guardRate A

theorem symbolRate_pos (ha : 1 ≤ A) : 0 < symbolRate A := by
  have ha' := zero_lt_one.trans_le ha
  have hg := zero_lt_one.trans_le (guard_ge ha)
  unfold symbolRate
  positivity

omit [NeZero k] in
theorem symbol_scale (ha : 1 ≤ A) (hl : 1 ≤ load q k) :
    16 * width A (load q k) * (guardRate A*k) =
      symbolRate A * k * Real.sqrt (load q k) := by
  have ha' := zero_lt_one.trans_le ha
  have hl' := zero_lt_one.trans_le hl
  have hh : width A (load q k) = 4 * Real.sqrt A * Real.sqrt (load q k) := by
    apply (sq_eq_sq₀ (zero_le_one.trans (width_ge ha hl)) (by positivity)).mp
    rw [width_sq ha hl,mul_pow,mul_pow,Real.sq_sqrt ha'.le,Real.sq_sqrt hl'.le]
    ring
  rw [hh,symbolRate]
  ring

theorem VisibleFit.symbol_moment (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (h : VisibleFit (width A (load q k)) (Real.exp (exponent A*k)) ξ)
    (hc : c ≠ e) (rev : Bool) (hm : 1 ≤ m) (hm' : m ≤ k) :
    Charge (fun x => ‖outcome c e rev x‖^(4*m) * readWeight ξ x)
      ((symbolRate A*k*Real.sqrt (load q k))^(4*m)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hg : 4 ≤ guardRate A := by unfold guardRate; linarith [exponent_nn ha]
  have hb : 1 ≤ Real.exp (exponent A*k) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (exponent_nn ha) hk.le)
  have hd : ((4*m:ℕ):ℝ) ≤ guardRate A*k := by
    push_cast
    exact mul_le_mul (by linarith) (by exact_mod_cast hm') (Nat.cast_nonneg m) (by linarith)
  have hp := fee_product (k := k) ha (le_refl (1:ℝ))
  simp only [mul_one] at hp
  rw [← symbol_scale ha hl]
  exact h.symbol_charge hb (width_ge ha hl) hc rev (mul_pos (by linarith) hk) hd (by omega)
    (hp.trans (Real.exp_le_one_iff.mpr (by linarith)))

/-- The second Gaussian estimate in the proof of Lemma S5.12, for the
same measured full prefix as the mixed word. The constant depends only
on the fixed instrument bound A. -/
theorem Chain.DataBounds.word_symbol_moment {P : Chain k q} {D : P.Split}
    (h : DataBounds D A r) (s : Fin (q+1)) :
    ∃ (L : Layers) (a : L.Rows (Data k)) (ξ : Packed L k s.val (P.X s)),
      Tracks a (P.fieldAt s) ξ ∧
      ∀ c e : Bit, c ≠ e → ∀ rev : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ k →
      Charge (fun x => ‖outcome c e rev x‖^(4*m) * readWeight ξ x)
        ((symbolRate A*k*Real.sqrt (load q k))^(4*m)) := by
  obtain ⟨L,a,v,ht,hr⟩ := h.front_all s
  let u : Axes k := ⟨fun _ => Pi.single (0 : Fin k) 1,
    fun _ => by simp [weight,Pi.single_apply,apply_ite norm]⟩
  exact ⟨L,a,v,ht,fun _ _ hc rev _ hm hm' =>
    (hr u).fit.symbol_moment h.large h.full hc rev hm hm'⟩

end QuantumSwitch.Accuracy.Optimal.Moments
