import Accuracy.Optimal.Moments.Moving

/-! # Interpolation of long products against the endpoint moment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {v : X × H → ℂ} {D W : ℝ}

theorem Interference.double (h : Interference A k P)
    (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hw : reserve P v m k ≤ W)
    (ih : ∀ r : ℕ, p < r → r ≤ m+m → Level A P v k m D W r)
    {j : ℕ} (hp : 0 < p) (hj : p+j ≤ m) :
    Pure A (orbit P v j) p (radius k D p * W) := by
  have hw' := (reserve_nn _ _ _ _).trans hw
  have hd' := zero_le_one.trans hd
  constructor
  intro Y a T ht
  have he := h.moving hd hm hw ih j j p (ht.adj.mul ht) (by omega) (by omega)
    (by omega) (by omega)
  rw [← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,overlap_self,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _),radius_sq] at he
  exact mag_le _ (mul_nonneg ht.pos (mul_nonneg (bulk_nn hd') hw')) (he.trans_eq (by ring))

theorem Probes.levels (F : Probes k A) (h : Interference A k P)
    (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hw : reserve P v m k ≤ W)
    (hbase : ∀ r : ℕ, r ≤ m+m → Pure A v r (radius k D r * W))
    (p : ℕ) (hp : p ≤ m+m) : Level A P v k m D W p := by
  have aux (d : ℕ) : ∀ p : ℕ, m+m < p+d → p ≤ m+m → Level A P v k m D W p := by
    induction d with
    | zero => intro p e e'; omega
    | succ d ih =>
      intro p h₁ h₂ j hj
      rcases hj with h₃|h₃
      · subst j; rw [orbit_zero]; exact hbase p h₂
      by_cases h₄ : p = 0
      · subst p
        obtain ⟨M,_,hM⟩ := F.crude_pure
        simpa only [radius,bulk,slope,Nat.cast_zero,mul_zero,zero_div,zero_sub,neg_zero,
          pow_zero,Real.exp_zero,one_mul] using
          hM (orbit P v j) 0 W ((h.orbit_bound v (by omega)).trans hw)
      exact h.double hd hm hw (fun r hr h₅ => ih r (by omega) h₅) (by omega) h₃
  exact aux (m+m+1) p (by omega) hp

def mixRate (a : ℝ) := 4*shortRate a

theorem mixRate_ge (ha : 0 ≤ a) : 1 ≤ mixRate a := by
  unfold mixRate
  linarith [short_ge ha]

theorem Probes.level [NeZero k] (F : Probes k A) (h : Interference A k P)
    (ha : 0 ≤ a) (hm : 64*mixRate a*m ≤ k) (hi : Initially F.test v (Real.exp (a*k)))
    (hv : mag v ≤ 1) (p : ℕ) (hp : p ≤ m+m) :
    Level A P v k m (mixRate a) (reserve P v m k) p := by
  have hd := mixRate_ge ha
  apply F.levels h hd hm le_rfl _ p hp
  intro r hr
  have hk : m+m ≤ k := by
    have h₁ : (m:ℝ)+m ≤ k := by
      nlinarith only [hm,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m),
        (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact_mod_cast h₁
  have he := radius_ge hd hm hr
  rw [show mixRate a/4 = shortRate a by unfold mixRate; ring] at he
  have hw : mag v + Real.exp (-(k:ℝ)) ≤ reserve P v m k := by
    unfold reserve
    linarith [mag_nn (orbit P v m)]
  exact (F.short ha hi hv (hr.trans hk)).weaken (mul_le_mul he hw
    (add_nonneg (mag_nn _) (Real.exp_pos _).le) (bulk_nn (zero_le_one.trans hd)))

end QuantumSwitch.Accuracy.Optimal.Moments
