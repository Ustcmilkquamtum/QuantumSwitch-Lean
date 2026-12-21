import Accuracy.Optimal.Sectors.Resolve

/-! # Frame-A probes at the sector radius -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable {P : Chain k q} {D : P.Split}

/-- Recording needs a controlled chain but no restriction on z. -/
theorem record_bound (ha₀ : 1 ≤ A) (hl₀ : 1 ≤ load q k) (hp : P.Controlled A) (u : Axes k) (V : Basis k) (t : Fin (q+1)) {g : CMatrix (Data k)}
    (hg : Near (width A (load q k)) g) :
    weight (u.act t.val (P.X t) g *ᵥ P.state V t) ≤ Real.exp (exponent A*k) := by
  have ha := zero_lt_one.trans_le ha₀
  have hl := zero_lt_one.trans_le hl₀
  have hw := zero_lt_one.trans_le (width_ge ha₀ hl₀)
  obtain ⟨E,hE,he⟩ := hg.gram (width_ge ha₀ hl₀)
  have hs : 11/width A (load q k)^2 ≤ 1/A := by
    rw [width_sq ha₀ hl₀,div_le_div_iff₀ (by positivity) ha]
    nlinarith only [hl₀,ha,mul_le_mul_of_nonneg_left hl₀ ha.le]
  refine (hp.exponential u V (by positivity) hs t g hE he).trans ?_
  rw [width_sq ha₀ hl₀]
  apply Real.exp_le_exp.mpr
  have h₁ : 1 ≤ A := ha₀
  rw [exponent,show A*k*load q k*(11/(16*A*load q k)) = 11/16*(k:ℝ) by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k),(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

structure Incident (D : P.Split) (A r : ℝ) : Prop where
  large : 1 ≤ A
  full : 1 ≤ load q k
  nn : 0 ≤ r
  parameter : r ≤ 1/Real.sqrt (load q k)
  normalized : weight P.start ≤ 1
  controlled : P.Controlled A
  localGood : ∀ i, (D.slot i).Local A r

namespace Incident

variable [NeZero k] {r : ℝ} (h : Incident D A r)
include h

omit [NeZero k] in
theorem width_bound : 1 ≤ width A (load q k) := width_ge h.large h.full

omit [NeZero k] in
theorem input_test (i : Fin q) (V : Basis k) {g : CMatrix (Data k)}
    (hg : Tested (width A (load q k)) g) :
    Bound (1 + (11/load q k)*(A/k)) ((D.slot i).plug (V.val*g⁻¹)) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hw := zero_lt_one.trans_le h.width_bound
  have hx : 1 / width A (load q k) ≤ 1 / Real.sqrt (load q k) :=
    one_div_le_one_div_of_le (by positivity) (width_wide h.large h.full)
  have hr := h.parameter
  have hs : (1 / width A (load q k))^2 ≤ 1 / load q k := by
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hl.le,one_pow]
  have ht : 1 / width A (load q k) ≤ 1 := (div_le_one hw).mpr h.width_bound
  rcases hg.inverse h.width_bound with ⟨u,c,d,hd,hb,he⟩|⟨u,c,e,hne,he⟩
  · rw [he]
    rw [div_pow,one_pow] at hs
    have hu : 1 / load q k ≤ 1 := (div_le_one hl).mpr h.full
    apply ((h.localGood i).radial ha.le (D.iso i) V u c hd (hb.trans (hs.trans hu))).mono
    rw [show 11/load q k = 11*(1/load q k) by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
  rw [he]
  have h₁ := mul_le_mul hx hr h.nn (by positivity)
  rw [← sq,div_pow,Real.sq_sqrt hl.le,one_pow] at h₁
  apply ((h.localGood i).tilt ha.le h.nn (D.iso i) V u hne (by positivity) ht).mono
  rw [show 11/load q k = 11*(1/load q k) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

theorem tilt_frame (V : Basis k) (t : Fin (q+1)) {g : CMatrix (Data k)}
    (hg : Tested (width A (load q k)) g) :
    weight (D.value (V.val*g⁻¹) t) ≤ Real.exp (exponent A*k) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine (D.value_exp h.normalized (by positivity : 0 ≤ (11/load q k)*(A/k))
    (fun i => h.input_test i V hg) t).trans_eq ?_
  congr 1
  calc
    _ = (11/load q k)*(A/k)*((k:ℝ)^2*load q k) := by rw [load_id]
    _ = _ := by unfold exponent; field_simp

theorem rank_one (V : Basis k) (i : Fin (q+1)) {w : Data k → ℂ}
    (hw : weight w = 1) :
    weight (D.value (V.val*tilt w) i) ≤ Real.exp (12*A*k*load q k) := by
  have ha := zero_lt_one.trans_le h.large
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine (D.value_exp h.normalized (by positivity : 0 ≤ 12*(A/k))
    (fun s => slot_rank_one (h.localGood s) ha.le (D.iso s) hw V) i).trans_eq ?_
  congr 1
  calc
    _ = 12*(A/k)*((k:ℝ)^2*load q k) := by rw [load_id]
    _ = _ := by field_simp

theorem calibrated (ha : 4 ≤ A) (i : Fin (q+1)) :
    Calibrated (fun g => D.value g i) A (load q k) := by
  refine ⟨ha,h.full,D.value_poly i,?_,?_,?_,fun V _ hg => h.tilt_frame V i hg,
    fun V _ hw => h.rank_one V i hw⟩
  · intro V
    rw [D.value_basis,D.weight_eq]
    exact h.normalized
  · intro u V t ht hb
    rw [D.value_basis]
    exact h.controlled.count u V (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) hb i
  intro u V g hg
  rw [D.value_basis]
  exact record_bound h.large h.full h.controlled u V i hg

theorem sectors (ha : 4 ≤ A) (i : Fin (q+1)) :
    SectorBound (small A) (Sectors.large A) (threshold A) (load q k) (P.fieldAt i) := by
  have he : P.fieldAt i = actual (fun g => D.value g i) :=
    funext fun V => (D.value_basis V i).symm
  rw [he]
  exact (h.calibrated ha i).sectors

end Incident

end QuantumSwitch.Accuracy.Optimal.Sectors
