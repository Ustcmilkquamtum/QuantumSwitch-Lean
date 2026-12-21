import Accuracy.Optimal.Precision.Readout

/-!
# Record and word estimates on the actual decoded purification

Both estimates keep the constants independent of the number of
outcomes, of the unobserved memories, and of the protocol. Neither
estimate requires measuring a released A test before the last cut.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 850000

variable {q : ℕ}

theorem block_asChoice {P : Chain k q} (J : Readout k P.Last) (c e : Bit) (V : Basis k) :
    J.block c e (P.run V) = (Readout.asChoice (P := P) J).blockCost c e V := rfl

theorem word_asChoice [NeZero k] {P : Chain k q} (J : Readout k P.Last) (c e : Bit) :
    J.word c e P.run = (Readout.asChoice (P := P) J).wordCost c e := rfl

namespace Recording

variable (R : Recording k K q) (C : Circuit k K (2*q)) (d : R.live 0)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) (p : Trial K)

abbrev outside (Z : Register) := Register.of (R.End × C.env × Z)

variable [NeZero k] [NeZero K] {Z : Register}

def watched (L : Matrix Z (External k K) ℂ) (V : Basis k) :
    Tape k q × R.outside C Z → ℂ :=
  R.store d (decode (source C G O {F with VA := V}) p L)

theorem watched_eq (S : Experiment C) (L : Matrix Z (External k K) ℂ) :
    R.watched C d G O F p L =
      fun V => ((1 : CMatrix (Tape k q)) ⊗ₖ S.finish R L) *ᵥ
        (R.chain S.deck G O F (S.start R d p)).run V :=
  funext fun V => S.stored_decode R d G O {F with VA := V} p L

theorem block_eq (S : Experiment C)
    {L : Matrix Z (External k K) ℂ} (hL : Bound 1 L)
    (J : Readout k (R.outside C Z)) (c e : Bit) (V : Basis k) :
    J.block c e (R.watched C d G O F p L V) =
      (Readout.asChoice (P := R.chain S.deck G O F (S.start R d p))
        (J.pre (S.finish R L) (S.finish_bound R hL))).blockCost c e V := by
  rw [R.watched_eq C d G O F p S]
  rw [← block_asChoice]
  exact J.block_pre (Y := (R.chain S.deck G O F (S.start R d p)).Last)
    (S.finish R L) (S.finish_bound R hL) c e ((R.chain S.deck G O F (S.start R d p)).run V)

theorem word_eq (S : Experiment C)
    {L : Matrix Z (External k K) ℂ} (hL : Bound 1 L)
    (J : Readout k (R.outside C Z)) (c e : Bit) :
    J.word c e (R.watched C d G O F p L) =
      (Readout.asChoice (P := R.chain S.deck G O F (S.start R d p))
        (J.pre (S.finish R L) (S.finish_bound R hL))).wordCost c e := by
  rw [R.watched_eq C d G O F p S]
  rw [← word_asChoice]
  exact J.word_pre (Y := (R.chain S.deck G O F (S.start R d p)).Last)
    (S.finish R L) (S.finish_bound R hL) c e (f := (R.chain S.deck G O F (S.start R d p)).run)
    (Readout.regular_run (R.split S.deck G O F (S.start R d p)))

end Recording

def Steering (A B : ℝ) (k₀ : ℕ) : Prop :=
  ∀ {k K q : ℕ} [NeZero k] [NeZero K], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (R : Recording k K q) (C : Circuit k K (2*q)) (d : R.live 0)
      (G : Geometry k) (O : Angles k K) (F : Frames k K) (p : Trial K),
      R.HasBudget G d A → R.valid G →
      ∀ {Z : Register} {L : Matrix Z (External k K) ℂ}, Bound 1 L →
      ∀ (J : Readout k (R.outside C Z)) (c e : Bit), c ≠ e →
      (∀ V, J.block c e (R.watched C d G O F p L V) ≤ B * (k : ℝ)^3 * load q k) ∧
      (∀ z : ℝ, 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) → Bound (z^2) (metric G) →
        J.word c e (R.watched C d G O F p L) ≤ B * (q : ℝ)^2)

theorem steering_estimates (hb : RecordEstimate) (hw : PrefixEstimate)
    {A : ℝ} (hA : 1 ≤ A) : ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, Steering A B k₀ := by
  obtain ⟨B,hB,b,hb⟩ := hb A hA
  obtain ⟨W,hW,w,hw⟩ := hw A hA
  refine ⟨max B W, lt_max_of_lt_left hB, max b w, ?_⟩
  intro k K q _ _ hk hL R C d G O F p hp hv Z L hL' J c e hc
  obtain ⟨S⟩ := experiment_of_comb C
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hl : 1 ≤ load q k := (Real.one_le_sqrt.mpr h1).trans hL
  let P := R.chain S.deck G O F (S.start R d p)
  let D : P.Split := R.split S.deck G O F (S.start R d p)
  have ht : P.Controlled A := R.controlled G d S O F p hp
  have hs : weight P.start ≤ 1 := (S.start_weight R d p).le
  constructor
  · intro V
    rw [R.block_eq C d G O F p S hL']
    exact (hb ((le_max_left _ _).trans hk) hl P hs ht D _ c e hc V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (zero_le_one.trans hl))
  · intro z hz hz' hG
    rw [R.word_eq C d G O F p S hL']
    exact (hw ((le_max_right _ _).trans hk) hL z hz hz' P hs ht D
      (R.local_bound S.deck O F (S.start R d p) hv hz hG hA) _ c e hc).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QuantumSwitch.Accuracy.Optimal.Precision
