import Accuracy.Optimal.Moderate.Machine

/-!
# Conditional symmetric scores of the private instrument
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  [DecidableEq (Space C (Private k) (Fin k))]
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

variable {M : Machine k n} {z : M.Config} {I : Finset (Fin n)} {G : Type}
    {u : Batch C (M.Memory z)}

omit [NeZero k] in
theorem stageX_smul [Fintype A] (s : Fin n) (N : Matrix (Fin k × B) (Fin k × A) ℂ)
    (c : ℂ) (u : Table n k (A × G)) :
    stageX s N (c • u) = c • stageX s N u := by
  funext ⟨x,a,y⟩
  simp only [stageX,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

omit [NeZero k] in
theorem avg_smul [Fintype G] [DecidableEq G] (whole : Bool) (I : Finset (Fin n))
    (c : ℂ) (u : Table n k G) : averaging whole I (c • u) = c • averaging whole I u :=
  Matrix.mulVec_smul _ _ _

theorem retained_average (hs : s ∉ I) (whole : Bool) (D : Geometry k)
    (u : Batch C (M.Memory z)) :
    ∑ f : Flag, ∑ r : M.Outcome z s f,
        weight (averaging whole I (stageX s (M.op z s f r) (readSlot C s D f u))) ≤
      weight (averaging whole I u) := by
  refine le_trans ?_ (readMass_le s (averaging whole I u))
  rw [← readSlot_sum s D]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [stageX_avg whole hs,readSlot_avg whole hs]
  exact stageX_total s _ (M.op_bound z s f) _

theorem fresh_average (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) (whole : Bool) (hs : s ∉ I) :
    ∑ r : M.Outcome z s (true,.inl d),
      weight (averaging whole (insert s I)
        (stageX s (M.op z s (true,.inl d) r) (readSlot C s D (true,.inl d) u))) ≤
      symFactors k (rate p d / 4) I.card * weight (averaging whole I u) := by
  have he := fresh_step hp hb hu d whole hs _ (M.op_bound z s (true,.inl d))
  simp only [readSlot_active,stageX_smul,avg_smul,weight_scale,norm_inv,
    ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (‖(2 : ℂ)‖⁻¹)^2)).trans ?_
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num,symFactors]
  exact le_of_eq (by ring)

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem fresh_count (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) :
    ∑ r : M.Outcome z s (true,.inl d),
      weight (stageX s (M.op z s (true,.inl d) r) (readSlot C s D (true,.inl d) u)) ≤
      rate p d / 4 * weight u := by
  refine (stageX_total s _ (M.op_bound z s (true,.inl d)) _).trans ?_
  rw [readSlot_active,weight_scale,norm_inv,show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (hu.release_weight hp hb d)
    (by positivity : 0 ≤ ((2 : ℝ)⁻¹)^2)).trans (le_of_eq (by ring))


end QuantumSwitch.Accuracy.Optimal.Moderate
